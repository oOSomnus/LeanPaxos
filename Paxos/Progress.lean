import Paxos.Safety

/-!
# Conditional termination

An asynchronous scheduler can always stop delivering messages. To prove
termination, we name the actions that must receive service and the ballot
that must stay free of preemption at the live majority.
-/

namespace Paxos

/-- An action is enabled if the role can produce a legal event of that kind. -/
def Enabled (s : State n Value) (action : Action n Value) : Prop :=
  ∃ e : Event n Value, e.action = action ∧ Legal s e

/-- From any time on the selected suffix, an action that stays enabled must
be scheduled at some finite later time. -/
def WeaklyFairFrom (run : Execution n Value) (start : Nat) (action : Action n Value) : Prop :=
  ∀ t, start ≤ t → (∀ j, t ≤ j → Enabled (run.state j) action) →
    ∃ j, t ≤ j ∧ (run.event j).action = action

/-- After `start`, no member of `q` processes a promise or accept event above
`b`. Events for other acceptors and lower ballots may still interleave. -/
def NoPreemption (run : Execution n Value) (start : Nat) (b : Ballot) (q : Quorum n) : Prop :=
  ∀ t, start ≤ t → match run.event t with
    | .promise a k _ | .accept a k _ => q a = true → k ≤ b
    | _ => True

/-- The conditions describe a distinguished ballot, a live majority, and a
learner that can receive its votes. Fairness is needed only for these roles. -/
structure ProgressAssumptions (run : Execution n Value) (start : Nat) (b : Ballot)
    (q : Quorum n) (learner : Learner) : Prop where
  majority : Majority q
  input : ∃ v, Submitted (run.state start) v
  unused : ¬ Started (run.state start) b
  fresh : ∀ a, q a = true → Below ((run.state start).promised a) b
  noPreemption : NoPreemption run start b q
  prepareFair : WeaklyFairFrom run start (.prepare b)
  promiseFair : ∀ a, q a = true → WeaklyFairFrom run start (.promise a b)
  issueFair : WeaklyFairFrom run start (.issue b)
  acceptFair : ∀ a, q a = true → WeaklyFairFrom run start (.accept a b)
  learnFair : WeaklyFairFrom run start (.learn learner b)

/-- Fairness proves a milestone when its action is enabled as long as the
milestone is missing, and performing the action establishes the milestone. -/
private theorem eventually_of_fair {run : Execution n Value} {start base : Nat}
    {action : Action n Value} (fair : WeaklyFairFrom run start action) (after : start ≤ base)
    (done : Nat → Prop)
    (enabled : ∀ t, base ≤ t → ¬ done t → Enabled (run.state t) action)
    (fires : ∀ t, base ≤ t → (run.event t).action = action → done (t + 1)) :
    ∃ t, base ≤ t ∧ done t := by
  classical
  by_cases eventual : ∃ t, base ≤ t ∧ done t
  · exact eventual
  · -- If the milestone never happens, the action stays enabled forever.
    -- Fairness supplies an occurrence, which contradicts that supposition.
    obtain ⟨t, later, fired⟩ := fair base after (fun j hj =>
      enabled j hj (fun hd => eventual ⟨j, hj, hd⟩))
    exact (eventual ⟨t + 1, by omega, fires t later fired⟩).elim

/-- A finite collection of persistent facts holds together at a finite time.
Take the later of the times for the head and the rest of the list. -/
private theorem collect {α : Type} (xs : List α) (base : Nat) (p : α → Nat → Prop)
    (persists : ∀ a i j, i ≤ j → p a i → p a j)
    (eventual : ∀ a ∈ xs, ∃ t, base ≤ t ∧ p a t) :
    ∃ t, base ≤ t ∧ ∀ a ∈ xs, p a t := by
  induction xs with
  | nil => exact ⟨base, Nat.le_refl base, by simp⟩
  | cons a rest ih =>
    obtain ⟨i, hi, head⟩ := eventual a (by simp)
    obtain ⟨j, _, tail⟩ := ih (fun x hx => eventual x (List.mem_cons_of_mem a hx))
    have i_le : i ≤ max i j := Nat.le_max_left _ _
    have j_le : j ≤ max i j := Nat.le_max_right _ _
    refine ⟨max i j, Nat.le_trans hi i_le, ?_⟩
    intro x member
    rcases List.mem_cons.mp member with same | inTail
    · subst x
      exact persists a i _ i_le head
    · exact persists x j _ j_le (tail x inTail)

private theorem collect_majority (q : Quorum n) (base : Nat) (p : Fin n → Nat → Prop)
    (persists : ∀ a i j, i ≤ j → p a i → p a j)
    (eventual : ∀ a, q a = true → ∃ t, base ≤ t ∧ p a t) :
    ∃ t, base ≤ t ∧ ∀ a, q a = true → p a t := by
  obtain ⟨t, after, all⟩ := collect ((List.finRange n).filter q) base p persists
    (fun a h => eventual a (List.mem_filter.mp h).2)
  exact ⟨t, after, fun a member => all a (List.mem_filter.mpr ⟨List.mem_finRange a, member⟩)⟩

/-- A finite set of replies is either all empty or contains a greatest ballot.
The list induction explicitly compares the head with the best tail report. -/
private theorem largest_report (q : Quorum n) (report : Fin n → Option (Vote Value))
    (xs : List (Fin n)) :
    (∀ a ∈ xs, q a = true → report a = none) ∨
      (∃ a k v, a ∈ xs ∧ q a = true ∧ report a = some (k, v) ∧
        ∀ x ∈ xs, ∀ j w, q x = true → report x = some (j, w) → j ≤ k) := by
  classical
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons a rest ih =>
    -- First decide whether the head contributes a nonempty reply.
    by_cases head : ∃ k v, q a = true ∧ report a = some (k, v)
    · obtain ⟨k, v, inQ, selected⟩ := head
      have boundHead : ∀ j w, report a = some (j, w) → j ≤ k := by
        intro j w other
        rw [selected] at other
        cases other
        exact Nat.le_refl k
      rcases ih with empty | ⟨x, j, w, hx, xq, xReport, boundTail⟩
      · refine Or.inr ⟨a, k, v, by simp, inQ, selected, ?_⟩
        intro y hy b z yq response
        rcases List.mem_cons.mp hy with same | restMember
        · subst y
          exact boundHead b z response
        · rw [empty y restMember yq] at response
          cases response
      · by_cases tailWins : k ≤ j
        · refine Or.inr ⟨x, j, w, List.mem_cons_of_mem a hx, xq, xReport, ?_⟩
          intro y hy b z yq response
          rcases List.mem_cons.mp hy with same | restMember
          · subst y
            exact Nat.le_trans (boundHead b z response) tailWins
          · exact boundTail y restMember b z yq response
        · refine Or.inr ⟨a, k, v, by simp, inQ, selected, ?_⟩
          intro y hy b z yq response
          rcases List.mem_cons.mp hy with same | restMember
          · subst y
            exact boundHead b z response
          · exact Nat.le_trans (boundTail y restMember b z yq response)
              (Nat.le_of_lt (Nat.lt_of_not_le tailWins))
    · have headEmpty : q a = true → report a = none := by
        intro inQ
        cases info : report a with
        | none => rfl
        | some last => exact (head ⟨last.1, last.2, inQ, info⟩).elim
      rcases ih with empty | ⟨x, j, w, hx, xq, xReport, boundTail⟩
      · refine Or.inl ?_
        intro y hy yq
        rcases List.mem_cons.mp hy with same | restMember
        · subst y
          exact headEmpty yq
        · exact empty y restMember yq
      · refine Or.inr ⟨x, j, w, List.mem_cons_of_mem a hx, xq, xReport, ?_⟩
        intro y hy b z yq response
        rcases List.mem_cons.mp hy with same | restMember
        · subst y
          rw [headEmpty yq] at response
          cases response
        · exact boundTail y restMember b z yq response

/-- The Phase 2 selection guard always has a witness once replies are present. -/
private theorem selection_exists (q : Quorum n) (report : Fin n → Option (Vote Value))
    (fallback : Value) : ∃ v, Selection q report fallback v := by
  classical
  rcases largest_report q report (List.finRange n) with empty | ⟨a, b, v, _, inQ, best, bound⟩
  · exact ⟨fallback, Or.inl ⟨rfl, fun x => empty x (List.mem_finRange x)⟩⟩
  · exact ⟨v, Or.inr ⟨a, b, inQ, best,
      fun x => bound x (List.mem_finRange x)⟩⟩

/-- Freshness and absence of preemption keep each live member's promise at
or below the distinguished ballot throughout the suffix. -/
private theorem stable_bound {run : Execution n Value} {start b : Nat} {q : Quorum n}
    {learner : Learner} (h : ProgressAssumptions run start b q learner)
    {a : Fin n} (member : q a = true) (t : Nat) (after : start ≤ t) :
    AtMost ((run.state t).promised a) b := by
  induction t with
  | zero =>
    have same : start = 0 := by omega
    simpa [same] using (h.fresh a member).atMost
  | succ t ih =>
    by_cases earlier : start ≤ t
    · have prior := ih earlier
      have allowed := h.noPreemption t earlier
      have update := (run.step t).result
      change AtMost ((run.state (t + 1)).promised a) b
      rw [update]
      generalize run.event t = e at allowed ⊢
      cases e <;> try exact prior
      case promise target k previous =>
        by_cases same : a = target
        · subst a
          intro p hp
          have eq : k = p := by simpa [State.advance] using hp
          exact eq ▸ allowed member
        · simpa [State.advance, same] using prior
      case accept target k v =>
        by_cases same : a = target
        · subst a
          intro p hp
          have eq : k = p := by simpa [State.advance] using hp
          exact eq ▸ allowed member
        · simpa [State.advance, same] using prior
    · have same : start = t + 1 := by omega
      simpa [same] using (h.fresh a member).atMost

private theorem eventually_prepared {run : Execution n Value} {start b : Nat} {q : Quorum n}
    {l : Learner} (h : ProgressAssumptions run start b q l) :
    ∃ t, start < t ∧ Started (run.state t) b := by
  obtain ⟨fallback, input⟩ := h.input
  suffices prepared : ∃ t, start ≤ t ∧ Started (run.state t) b by
    obtain ⟨t, later, sent⟩ := prepared
    have different : start ≠ t := by
      intro same
      subst t
      exact h.unused sent
    exact ⟨t, Nat.lt_of_le_of_ne later different, sent⟩
  apply eventually_of_fair h.prepareFair (Nat.le_refl start) (fun t => Started (run.state t) b)
  · intro t later missing
    exact ⟨.prepare b fallback, rfl, run.event_persists later input, missing⟩
  · intro t _ fired
    have sent := (run.step t).new_event
    generalize run.event t = e at fired sent
    cases e <;> simp [Event.action] at fired
    case prepare k v =>
      subst k
      exact ⟨v, sent⟩

private theorem eventually_issued {run : Execution n Value} {start b : Nat} {q : Quorum n}
    {l : Learner} (h : ProgressAssumptions run start b q l) :
    ∃ t, start ≤ t ∧ Issued (run.state t) b := by
  classical
  obtain ⟨base, laterThanStart, fallback, prepare⟩ := eventually_prepared h
  have after := Nat.le_of_lt laterThanStart
  -- Each live acceptor eventually replies unless somebody has already issued
  -- this ballot. Both alternatives persist, so a majority reaches them together.
  have one (a : Fin n) (member : q a = true) :
      ∃ t, base ≤ t ∧ (Issued (run.state t) b ∨ Replied (run.state t) a b) := by
    apply eventually_of_fair (h.promiseFair a member) after
      (fun t => Issued (run.state t) b ∨ Replied (run.state t) a b)
    · intro t later missing
      have bound := stable_bound h member t (Nat.le_trans after later)
      have below : Below ((run.state t).promised a) b := by
        intro k promised
        have le := bound k promised
        rcases Nat.eq_or_lt_of_le le with same | lower
        · subst k
          have facts := invariant (run.reachable t)
          rcases facts.acceptor.promiseOrigin a b promised with reply | ⟨v, vote⟩
          · exact (missing (Or.inr reply)).elim
          · exact (missing (Or.inl ⟨v, facts.message.voteIssued a b v vote⟩)).elim
        · exact lower
      exact ⟨.promise a b ((run.state t).lastAccepted a), rfl,
        ⟨fallback, run.event_persists later prepare⟩, below, rfl⟩
    · intro t _ fired
      have sent := (run.step t).new_event
      generalize run.event t = e at fired sent
      cases e <;> simp [Event.action] at fired
      case promise target k previous =>
        obtain ⟨rfl, rfl⟩ := fired
        exact Or.inr ⟨previous, sent⟩
  have persist (a : Fin n) (i j : Nat) (order : i ≤ j)
      (done : Issued (run.state i) b ∨ Replied (run.state i) a b) :
      Issued (run.state j) b ∨ Replied (run.state j) a b := by
    rcases done with ⟨v, issue⟩ | ⟨p, response⟩
    · exact Or.inl ⟨v, run.event_persists order issue⟩
    · exact Or.inr ⟨p, run.event_persists order response⟩
  obtain ⟨ready, readyAfter, all⟩ := collect_majority q base _ persist one
  have readyStart := Nat.le_trans after readyAfter
  suffices completed : ∃ t, ready ≤ t ∧ Issued (run.state t) b by
    obtain ⟨t, later, issue⟩ := completed
    exact ⟨t, Nat.le_trans readyStart later, issue⟩
  apply eventually_of_fair h.issueFair readyStart (fun t => Issued (run.state t) b)
  · intro t later missing
    have replies (a : Fin n) (member : q a = true) : Replied (run.state t) a b :=
      (persist a ready t later (all a member)).resolve_left missing
    -- Choose the actual snapshot from each reply. The function's value
    -- outside the majority is irrelevant to the Phase 2 guard.
    let report (a : Fin n) : Option (Vote Value) :=
      if member : q a = true then Classical.choose (replies a member) else none
    have reports : Reports (run.state t) b q report := by
      intro a member
      simpa [report, member] using Classical.choose_spec (replies a member)
    obtain ⟨v, selected⟩ := selection_exists q report fallback
    have prepareNow := run.event_persists (Nat.le_trans readyAfter later) prepare
    exact ⟨.issue b v, rfl, missing, fallback, prepareNow, q, h.majority, report, reports, selected⟩
  · intro t _ fired
    have sent := (run.step t).new_event
    generalize run.event t = e at fired sent
    cases e <;> simp [Event.action] at fired
    case issue k v =>
      subst k
      exact ⟨v, sent⟩

private theorem eventually_chosen {run : Execution n Value} {start b : Nat} {q : Quorum n}
    {l : Learner} (h : ProgressAssumptions run start b q l) :
    ∃ t, start ≤ t ∧ ∃ v, Chosen (run.state t) b v := by
  obtain ⟨base, after, v, issue⟩ := eventually_issued h
  have one (a : Fin n) (member : q a = true) : ∃ t, base ≤ t ∧ Voted (run.state t) a b := by
    apply eventually_of_fair (h.acceptFair a member) after (fun t => Voted (run.state t) a b)
    · intro t later missing
      exact ⟨.accept a b v, rfl, run.event_persists later issue,
        stable_bound h member t (Nat.le_trans after later), missing⟩
    · intro t _ fired
      have sent := (run.step t).new_event
      generalize run.event t = e at fired sent
      cases e <;> simp [Event.action] at fired
      case accept target k w =>
        obtain ⟨rfl, rfl⟩ := fired
        exact ⟨w, sent⟩
  have persist (a : Fin n) (i j : Nat) (order : i ≤ j) (vote : Voted (run.state i) a b) :
      Voted (run.state j) a b := by
    obtain ⟨w, sent⟩ := vote
    exact ⟨w, run.event_persists order sent⟩
  obtain ⟨t, later, all⟩ := collect_majority q base _ persist one
  refine ⟨t, Nat.le_trans after later, v, q, h.majority, ?_⟩
  intro a member
  obtain ⟨w, vote⟩ := all a member
  -- The acceptors can only vote for the unique issued value at this ballot.
  have facts := (invariant (run.reachable t)).message
  have same := facts.issueUnique b w v (facts.voteIssued a b w vote)
    (run.event_persists later issue)
  simpa [same] using vote

/-- Under the stated conditions, the distinguished ballot eventually has a
chosen value and the designated learner has recorded that same value. -/
theorem conditional_termination {run : Execution n Value} {start b : Nat} {q : Quorum n}
    {l : Learner} (h : ProgressAssumptions run start b q l) :
    ∃ t, start ≤ t ∧ ∃ v, Chosen (run.state t) b v ∧ Learned (run.state t) l v := by
  obtain ⟨base, after, v, chosen⟩ := eventually_chosen h
  have chosenFrom (t : Nat) (later : base ≤ t) : Chosen (run.state t) b v :=
    run.chosen_persists later chosen
  have eventually : ∃ t, base ≤ t ∧ ∃ w, Learned (run.state t) l w := by
    apply eventually_of_fair h.learnFair after (fun t => ∃ w, Learned (run.state t) l w)
    · intro t later missing
      exact ⟨.learn l b v, rfl, chosenFrom t later, missing⟩
    · intro t _ fired
      have sent := (run.step t).new_event
      generalize run.event t = e at fired sent
      cases e <;> simp [Event.action] at fired
      case learn learner k w =>
        obtain ⟨rfl, rfl⟩ := fired
        exact ⟨w, _, sent⟩
  obtain ⟨t, later, w, learned⟩ := eventually
  -- The learner might have decided at another ballot before this one. The
  -- safety theorem equates that earlier decision with this ballot's value.
  obtain ⟨c, earlierChosen⟩ := learned_chosen (run.reachable t) learned
  have same := agreement (run.reachable t) earlierChosen (chosenFrom t later)
  exact ⟨t, Nat.le_trans after later, v, chosenFrom t later, same ▸ learned⟩

end Paxos
