import Paxos.Progress

/-!
# Walk through an execution with three acceptors

Acceptors 0 and 1 choose 10 at ballot 0. The next proposer starts ballot 1
with fallback 20. Its majority contains acceptors 1 and 2, so the reply from
acceptor 1 makes the proposer carry 10 forward. Acceptor 2 promises ballot 1
before a delayed ballot 0 request reaches it.
-/

namespace Paxos.Examples

private def firstQuorum : Quorum 3 := fun a => decide (a.val = 0 ∨ a.val = 1)
private def secondQuorum : Quorum 3 := fun a => decide (a.val = 1 ∨ a.val = 2)

private theorem first_members {a : Fin 3} (member : firstQuorum a = true) :
    a = 0 ∨ a = 1 := by
  change decide (a.val = 0 ∨ a.val = 1) = true at member
  exact (of_decide_eq_true member).elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))

private theorem second_members {a : Fin 3} (member : secondQuorum a = true) :
    a = 1 ∨ a = 2 := by
  change decide (a.val = 1 ∨ a.val = 2) = true at member
  exact (of_decide_eq_true member).elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))

private def takeoverEvents : List (Event 3 Nat) :=
  [ .submit 10, .prepare 0 10, .promise 0 0 none, .promise 1 0 none,
    .issue 0 10, .accept 0 0 10, .accept 1 0 10, .submit 20,
    .prepare 1 20, .promise 1 1 (some (0, 10)), .promise 2 1 none,
    .issue 1 10, .accept 1 1 10, .accept 2 1 10, .learn 0 1 10 ]

private def takeoverEvent (t : Nat) : Event 3 Nat :=
  if t < 15 then (takeoverEvents[t]?).getD .idle else .idle

/-- Replay computes the proposed state at an index. The proofs below establish
that each proposed transition satisfies the protocol guards. -/
private def replay (event : Nat → Event 3 Nat) : Nat → State 3 Nat
  | 0 => State.initial
  | t + 1 => (replay event t).advance (event t)

-- These definitions let `simp` read the concrete example's log. The generic
-- proofs use the transition lemmas so they never have to compute a log.
attribute [local simp] replay takeoverEvent takeoverEvents State.Has State.advance State.initial

-- Closed inequalities help the simplifier distinguish the three acceptors.
@[local simp] private theorem zero_ne_one : (0 : Fin 3) ≠ 1 := by decide
@[local simp] private theorem zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
@[local simp] private theorem one_ne_zero : (1 : Fin 3) ≠ 0 := by decide
@[local simp] private theorem one_ne_two : (1 : Fin 3) ≠ 2 := by decide
@[local simp] private theorem two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
@[local simp] private theorem two_ne_one : (2 : Fin 3) ≠ 1 := by decide

private def laterReports (a : Fin 3) : Option (Vote Nat) :=
  if a = 1 then some (0, 10) else none

private theorem first_chosen : Chosen (replay takeoverEvent 7) 0 10 := by
  refine ⟨firstQuorum, by decide, ?_⟩
  intro a member
  rcases first_members member with rfl | rfl <;> decide

private theorem later_chosen : Chosen (replay takeoverEvent 14) 1 10 := by
  refine ⟨secondQuorum, by decide, ?_⟩
  intro a member
  rcases second_members member with rfl | rfl <;> decide

private theorem takeoverLegal (t : Nat) : Legal (replay takeoverEvent t) (takeoverEvent t) := by
  by_cases tail : 15 ≤ t
  · -- Once the listed events finish, this execution takes only idle steps.
    have outside : ¬ t < 15 := by omega
    simp only [takeoverEvent, ite_eq_right outside, Legal]
  · -- Check the guards for the fifteen concrete time indices.
    have index : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
        t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 := by omega
    rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · trivial
    · refine ⟨by decide, ?_⟩
      rintro ⟨v, sent⟩
      simp at sent
    · exact ⟨⟨10, by decide⟩, by simp [Below], rfl⟩
    · exact ⟨⟨10, by decide⟩, by simp [Below], rfl⟩
    · -- Both Phase 1 replies at ballot 0 are empty, so 10 is the fallback.
      refine ⟨?_, 10, by decide, firstQuorum, by decide, fun _ => none, ?_,
        Or.inl ⟨rfl, fun _ _ => rfl⟩⟩
      · rintro ⟨v, sent⟩
        simp at sent
      · intro a member
        rcases first_members member with rfl | rfl <;> decide
    · refine ⟨by decide, by simp [AtMost], ?_⟩
      rintro ⟨v, vote⟩
      simp at vote
    · refine ⟨by decide, by simp [AtMost], ?_⟩
      rintro ⟨v, vote⟩
      simp at vote
    · trivial
    · refine ⟨by decide, ?_⟩
      rintro ⟨v, sent⟩
      simp at sent
    · exact ⟨⟨20, by decide⟩, by simp [Below], rfl⟩
    · exact ⟨⟨20, by decide⟩, by simp [Below], rfl⟩
    · -- Only acceptor 1 remembers a vote in this majority. Its ballot 0
      -- report gives the Phase 2 request the carried-forward value 10.
      refine ⟨?_, 20, by decide, secondQuorum, by decide, laterReports, ?_, ?_⟩
      · rintro ⟨v, sent⟩
        simp at sent
      · intro a member
        rcases second_members member with rfl | rfl <;> decide
      · refine Or.inr ⟨1, 0, by decide, rfl, ?_⟩
        intro a j v member reply
        rcases second_members member with rfl | rfl
        · have same : 0 = j ∧ 10 = v := by simpa [laterReports] using reply
          exact Nat.le_of_eq same.1.symm
        · simp [laterReports] at reply
    · refine ⟨by decide, by simp [AtMost], ?_⟩
      rintro ⟨v, vote⟩
      simp at vote
    · refine ⟨by decide, by simp [AtMost], ?_⟩
      rintro ⟨v, vote⟩
      simp at vote
    · refine ⟨later_chosen, ?_⟩
      rintro ⟨v, b, sent⟩
      simp at sent

private def takeover : Execution 3 Nat where
  state := replay takeoverEvent
  event := takeoverEvent
  initial := rfl
  step := fun t => ⟨takeoverLegal t, rfl⟩

/-- The two overlapping majorities choose 10, and the learner records it. -/
example : Chosen (takeover.state 7) 0 10 ∧ Chosen (takeover.state 14) 1 10 ∧
    Learned (takeover.state 15) 0 10 :=
  ⟨first_chosen, later_chosen, 1, (takeover.step 14).new_event⟩

/-- Acceptor 2 sees a delayed request for ballot 0 after promising ballot 1.
Even though the ballot 0 request exists, its local promise blocks the vote. -/
example : ¬ Legal (takeover.state 11) (.accept 2 0 10) := by
  intro allowed
  have blocked : (1 : Nat) ≤ 0 := allowed.2.1 1 (by rfl)
  exact (by decide : ¬ (1 : Nat) ≤ 0) blocked

/-- The candidate 20 cannot be issued at ballot 1 after 10 was chosen. Even
an attempted issue with some other set of replies would have to obey safety. -/
example : ¬ Legal (takeover.state 11) (.issue 1 20) := by
  intro allowed
  have step : Step (takeover.state 11) (.issue 1 20)
      ((takeover.state 11).advance (.issue 1 20)) := ⟨allowed, rfl⟩
  have reached := Reachable.step (takeover.reachable 11) step
  have chosenNow : Chosen (takeover.state 11) 0 10 :=
    takeover.chosen_persists (by decide : 7 ≤ 11) first_chosen
  have chosenAfter := chosenNow.transport (fun _ => step.old_event)
  have impossible := issue_preserves_chosen (invariant reached) chosenAfter 1 20
    step.new_event (by decide : 0 < 1)
  exact (by decide : (20 : Nat) ≠ 10) impossible

/-- This scheduler submits an input once and then remains idle indefinitely. -/
private def idleEvent (t : Nat) : Event 3 Nat :=
  match t with
  | 0 => .submit 10
  | _ + 1 => .idle

private def idleRun : Execution 3 Nat where
  state := replay idleEvent
  event := idleEvent
  initial := rfl
  step := fun t => ⟨by cases t <;> trivial, rfl⟩

/-- Induction shows that each sent event in this run is a submission or an idle step. -/
private theorem idle_history (t : Nat) {e : Event 3 Nat} (sent : (idleRun.state t).Has e) :
    e = .submit 10 ∨ e = .idle := by
  induction t with
  | zero => exact (State.has_initial _ sent).elim
  | succ t ih =>
    rw [(idleRun.step t).result] at sent
    rcases (State.has_advance _ _ _).1 sent with new | past
    · change e = idleEvent t at new
      cases t with
      | zero => exact Or.inl new
      | succ _ => exact Or.inr new
    · exact ih past

example : (∀ t b v, ¬ Chosen (idleRun.state t) b v) ∧
    ¬ WeaklyFairFrom idleRun 1 (.prepare 0) := by
  constructor
  · intro t b v chosen
    obtain ⟨q, majority, votes⟩ := chosen
    obtain ⟨a, member, _⟩ := majority_intersects majority majority
    rcases idle_history t (votes a member) with impossible | impossible <;> cases impossible
  · intro fair
    have enabled (t : Nat) (after : 1 ≤ t) : Enabled (idleRun.state t) (.prepare 0) := by
      refine ⟨.prepare 0 10, rfl, idleRun.event_persists after ?_, ?_⟩
      · exact (idleRun.step 0).new_event
      · rintro ⟨fallback, prepare⟩
        rcases idle_history t prepare with impossible | impossible <;> cases impossible
    obtain ⟨t, after, scheduled⟩ := fair 1 (by decide) enabled
    cases t with
    | zero => omega
    | succ t =>
      change Action.idle = Action.prepare 0 at scheduled
      cases scheduled

end Paxos.Examples
