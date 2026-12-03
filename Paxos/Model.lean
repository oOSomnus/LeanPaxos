import Std

/-!
# A state machine for one Paxos decision

An execution consists of atomic steps. The scheduler can interleave steps for
any ballots and acceptors. `Fin n` is Lean's type of natural numbers below `n`,
so even a malformed event cannot name an acceptor outside the configuration.
`Value` is a type parameter. The protocol requires no way to order client values.
-/

namespace Paxos

universe u

abbrev Ballot := Nat
abbrev Learner := Nat
abbrev Quorum (n : Nat) := Fin n → Bool

/-- Count members in an enumeration. Each acceptor contributes either zero or one. -/
def countMembers (q : Quorum n) : List (Fin n) → Nat
  | [] => 0
  | a :: rest => (if q a then 1 else 0) + countMembers q rest

/-- `finRange` enumerates each acceptor once. A strict majority is more than half. -/
def Majority (q : Quorum n) : Prop :=
  n < 2 * countMembers q (List.finRange n)

instance (q : Quorum n) : Decidable (Majority q) :=
  inferInstanceAs (Decidable (n < 2 * countMembers q (List.finRange n)))

private theorem count_disjoint (q r : Quorum n) (xs : List (Fin n))
    (disjoint : ∀ a ∈ xs, ¬ (q a = true ∧ r a = true)) :
    countMembers q xs + countMembers r xs ≤ xs.length := by
  -- Induction on the list gives a bound for its tail. Disjointness means
  -- the head contributes at most one to the two counts combined.
  induction xs with
  | nil => simp [countMembers]
  | cons a xs ih =>
    have tail := ih (fun x hx => disjoint x (List.mem_cons_of_mem a hx))
    have head := disjoint a (by simp)
    cases hq : q a <;> cases hr : r a <;>
      simp [countMembers, hq, hr] at head ⊢ <;> omega

/-- Two strict majorities share an acceptor, whatever the configuration size. -/
theorem majority_intersects {q r : Quorum n} (hq : Majority q) (hr : Majority r) :
    ∃ a, q a = true ∧ r a = true := by
  classical
  -- If they were disjoint, their combined size would be at most `n`.
  by_cases h : ∃ a, q a = true ∧ r a = true
  · exact h
  · have bound := count_disjoint q r (List.finRange n)
      (fun a _ both => h ⟨a, both⟩)
    rw [List.length_finRange] at bound
    unfold Majority at hq hr
    -- `omega` checks the remaining linear arithmetic on natural numbers.
    omega

/-- An acceptance carries its ballot as well as its client value. -/
abbrev Vote (Value : Type u) := Ballot × Value

/-- An event records the actual message contents or the output of a learner. -/
inductive Event (n : Nat) (Value : Type u) where
  | submit (value : Value)
  | prepare (ballot : Ballot) (fallback : Value)
  | promise (acceptor : Fin n) (ballot : Ballot) (previous : Option (Vote Value))
  | issue (ballot : Ballot) (value : Value)
  | accept (acceptor : Fin n) (ballot : Ballot) (value : Value)
  | learn (learner : Learner) (ballot : Ballot) (value : Value)
  | idle
  deriving DecidableEq

/-- Fairness is about serving a role and ballot. The role can determine the
message payload once it has the necessary inputs. -/
inductive Action (n : Nat) (Value : Type u) where
  | submit (value : Value)
  | prepare (ballot : Ballot)
  | promise (acceptor : Fin n) (ballot : Ballot)
  | issue (ballot : Ballot)
  | accept (acceptor : Fin n) (ballot : Ballot)
  | learn (learner : Learner) (ballot : Ballot)
  | idle

def Event.action : Event n Value → Action n Value
  | .submit v => .submit v
  | .prepare b _ => .prepare b
  | .promise a b _ => .promise a b
  | .issue b _ => .issue b
  | .accept a b _ => .accept a b
  | .learn l b _ => .learn l b
  | .idle => .idle

/-- The two acceptor fields are durable. The newest event is at the head of the
history. Later steps may act on any earlier message in that history. -/
structure State (n : Nat) (Value : Type u) where
  promised : Fin n → Option Ballot
  lastAccepted : Fin n → Option (Vote Value)
  history : List (Event n Value)

def State.initial : State n Value where
  promised := fun _ => none
  lastAccepted := fun _ => none
  history := []

/-- Simultaneously record the event and apply its local updates. `Legal` below
specifies when this update is allowed. -/
def State.advance (s : State n Value) (e : Event n Value) : State n Value where
  promised := match e with
    | .promise a b _ | .accept a b _ => fun x => if x = a then some b else s.promised x
    | _ => s.promised
  lastAccepted := match e with
    | .accept a b v => fun x => if x = a then some (b, v) else s.lastAccepted x
    | _ => s.lastAccepted
  history := e :: s.history

abbrev State.Has (s : State n Value) (e : Event n Value) : Prop := e ∈ s.history

@[simp] theorem State.has_initial (e : Event n Value) :
    ¬ (State.initial : State n Value).Has e := by
  simp [State.Has, State.initial]

@[simp] theorem State.has_advance (s : State n Value) (e f : Event n Value) :
    (s.advance e).Has f ↔ f = e ∨ s.Has f := by
  simp [State.Has, State.advance]

/-- The newly appended event is visible immediately after the step. -/
theorem State.has_new (s : State n Value) (e : Event n Value) : (s.advance e).Has e :=
  (State.has_advance s e e).2 (Or.inl rfl)

/-- Previously sent messages remain visible. -/
theorem State.has_old {s : State n Value} {e f : Event n Value} (hf : s.Has f) :
    (s.advance e).Has f :=
  (State.has_advance s e f).2 (Or.inr hf)

/-- A missing promise imposes no bound. Phase 1 requires a strictly higher ballot. -/
def Below (p : Option Ballot) (b : Ballot) : Prop := ∀ k, p = some k → k < b

/-- Phase 2 also permits the ballot to which the acceptor has already promised. -/
def AtMost (p : Option Ballot) (b : Ballot) : Prop := ∀ k, p = some k → k ≤ b

theorem Below.atMost {p : Option Ballot} {b : Ballot} (h : Below p b) : AtMost p b :=
  fun k hk => Nat.le_of_lt (h k hk)

abbrev Submitted (s : State n Value) (v : Value) := s.Has (.submit v)
abbrev Started (s : State n Value) (b : Ballot) := ∃ v, s.Has (.prepare b v)
abbrev Issued (s : State n Value) (b : Ballot) := ∃ v, s.Has (.issue b v)
abbrev Replied (s : State n Value) (a : Fin n) (b : Ballot) := ∃ p, s.Has (.promise a b p)
abbrev Voted (s : State n Value) (a : Fin n) (b : Ballot) := ∃ v, s.Has (.accept a b v)
abbrev Learned (s : State n Value) (l : Learner) (v : Value) := ∃ b, s.Has (.learn l b v)

/-- A decision is chosen as soon as a majority votes for the same ballot and value. -/
def Chosen (s : State n Value) (b : Ballot) (v : Value) : Prop :=
  ∃ q : Quorum n, Majority q ∧ ∀ a, q a = true → s.Has (.accept a b v)

/-- Select the exact promise replies the proposer used. `none` in a reply means
that acceptor had never accepted anything when it made this promise. -/
def Reports (s : State n Value) (b : Ballot) (q : Quorum n)
    (report : Fin n → Option (Vote Value)) : Prop :=
  ∀ a, q a = true → s.Has (.promise a b (report a))

/-- When every report is empty, use the submitted fallback. Otherwise use the
value from a report whose accepted ballot is at least every reported ballot.
No comparison of client values is involved. -/
def Selection (q : Quorum n) (report : Fin n → Option (Vote Value))
    (fallback value : Value) : Prop :=
  (value = fallback ∧ ∀ a, q a = true → report a = none) ∨
  (∃ a k, q a = true ∧ report a = some (k, value) ∧
    ∀ x j v, q x = true → report x = some (j, v) → j ≤ k)

/-- The guards are the Paxos algorithm. In particular, the issue guard checks
actual Phase 1 replies and the selection rule. It does not assume agreement. -/
abbrev Legal (s : State n Value) : Event n Value → Prop
  | .submit _ => True
  | .prepare b fallback => Submitted s fallback ∧ ¬ Started s b
  | .promise a b previous =>
      Started s b ∧ Below (s.promised a) b ∧ previous = s.lastAccepted a
  | .issue b v =>
      ¬ Issued s b ∧ ∃ fallback, s.Has (.prepare b fallback) ∧
        ∃ q : Quorum n, Majority q ∧ ∃ report, Reports s b q report ∧
          Selection q report fallback v
  | .accept a b v => s.Has (.issue b v) ∧ AtMost (s.promised a) b ∧ ¬ Voted s a b
  | .learn l b v => Chosen s b v ∧ ¬ (∃ w, Learned s l w)
  | .idle => True

/-- A named event connects two states if its guard holds and the update is exact. -/
structure Step (s : State n Value) (e : Event n Value) (t : State n Value) : Prop where
  legal : Legal s e
  result : t = s.advance e

inductive Reachable : State n Value → Prop where
  | initial : Reachable State.initial
  | step : Reachable s → Step s e t → Reachable t

/-- Every index represents the state immediately before the event at that index. -/
structure Execution (n : Nat) (Value : Type u) where
  state : Nat → State n Value
  event : Nat → Event n Value
  initial : state 0 = State.initial
  step : ∀ t, Step (state t) (event t) (state (t + 1))

/-- Any execution prefix ends in a reachable state. -/
theorem Execution.reachable (run : Execution n Value) (t : Nat) : Reachable (run.state t) := by
  induction t with
  | zero =>
    rw [run.initial]
    exact Reachable.initial
  | succ t ih => exact Reachable.step ih (run.step t)

theorem Step.old_event {s t : State n Value} {e f : Event n Value}
    (step : Step s e t) (hf : s.Has f) : t.Has f := by
  rw [step.result]
  exact State.has_old hf

theorem Step.new_event {s t : State n Value} {e : Event n Value}
    (step : Step s e t) : t.Has e := by
  rw [step.result]
  exact State.has_new s e

/-- Induct on the distance from `start` to `finish`, carrying a sent event forward. -/
theorem Execution.event_persists (run : Execution n Value) {start finish : Nat}
    (order : start ≤ finish) {e : Event n Value} (sent : (run.state start).Has e) :
    (run.state finish).Has e := by
  induction finish with
  | zero =>
    have same : start = 0 := by omega
    simpa [same] using sent
  | succ t ih =>
    by_cases before : start ≤ t
    · exact (run.step t).old_event (ih before)
    · have same : start = t + 1 := by omega
      simpa [same] using sent

end Paxos
