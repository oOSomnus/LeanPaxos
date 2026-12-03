import Paxos.Model

/-!
# Safety without scheduling assumptions

An invariant is a property that holds at initialization and survives every
legal step. We first prove local facts about acceptors and their replies, then
use those facts to show that different ballots cannot choose different values.
-/

namespace Paxos

/-- When an acceptor already has a promise, a step can only raise it. -/
theorem promise_nondecreasing {s : State n Value} {e : Event n Value}
    (legal : Legal s e) {a : Fin n} {b : Ballot} (old : s.promised a = some b) :
    ∃ k, (s.advance e).promised a = some k ∧ b ≤ k := by
  -- Only a promise or an acceptance can update this field.
  cases e <;> try exact ⟨b, old, Nat.le_refl b⟩
  case promise target k previous =>
    by_cases same : a = target
    · subst a
      exact ⟨k, by simp [State.advance], Nat.le_of_lt (legal.2.1 b old)⟩
    · exact ⟨b, by simpa [State.advance, same] using old, Nat.le_refl b⟩
  case accept target k value =>
    by_cases same : a = target
    · subst a
      exact ⟨k, by simp [State.advance], legal.2.1 b old⟩
    · exact ⟨b, by simpa [State.advance, same] using old, Nat.le_refl b⟩

/-- Chosen certificates remain valid when their vote messages are carried forward. -/
theorem Chosen.transport {s t : State n Value} {b : Ballot} {v : Value}
    (chosen : Chosen s b v) (past : ∀ e, s.Has e → t.Has e) : Chosen t b v := by
  obtain ⟨q, majority, votes⟩ := chosen
  exact ⟨q, majority, fun a member => past _ (votes a member)⟩

/-- These facts describe the latest acceptance and the reason for a promise. -/
structure AcceptorFacts (s : State n Value) : Prop where
  latestVote : ∀ a b v, s.lastAccepted a = some (b, v) → s.Has (.accept a b v)
  latestCovers : ∀ a b v, s.Has (.accept a b v) →
    ∃ k w, s.lastAccepted a = some (k, w) ∧ b ≤ k
  voteBound : ∀ a b v, s.Has (.accept a b v) → ∃ k, s.promised a = some k ∧ b ≤ k
  promiseOrigin : ∀ a b, s.promised a = some b → Replied s a b ∨ Voted s a b

private theorem AcceptorFacts.advance {s : State n Value} {e : Event n Value}
    (old : AcceptorFacts s) (legal : Legal s e) : AcceptorFacts (s.advance e) := by
  constructor
  · -- An unchanged latest vote is still in the history. A new one is the event
    -- just appended by this step.
    intro a b v latest
    cases e <;> try exact State.has_old (old.latestVote a b v latest)
    case accept target k value =>
      by_cases same : a = target
      · subst a
        simp [State.advance] at latest
        obtain ⟨rfl, rfl⟩ := latest
        exact State.has_new s _
      · exact State.has_old (old.latestVote a b v (by
          simpa [State.advance, same] using latest))
  · -- A later acceptance cannot move the latest vote backward. Its guard
    -- requires a ballot at least as high as the promise left by any old vote.
    intro a b v vote
    rcases (State.has_advance s e _).1 vote with new | past
    · subst e
      exact ⟨b, v, by simp [State.advance], Nat.le_refl b⟩
    · have last := old.latestCovers a b v past
      cases e <;> try exact last
      case accept target k value =>
        by_cases same : a = target
        · subst a
          obtain ⟨p, promised, bound⟩ := old.voteBound target b v past
          exact ⟨k, value, by simp [State.advance],
            Nat.le_trans bound (legal.2.1 p promised)⟩
        · simpa [State.advance, same] using last
  · -- A new vote itself also records a promise. For an older vote, carry its
    -- promise bound through this step using monotonicity.
    intro a b v vote
    rcases (State.has_advance s e _).1 vote with new | past
    · subst e
      exact ⟨b, by simp [State.advance], Nat.le_refl b⟩
    · obtain ⟨p, promised, bound⟩ := old.voteBound a b v past
      obtain ⟨k, updated, grows⟩ := promise_nondecreasing legal promised
      exact ⟨k, updated, Nat.le_trans bound grows⟩
  · -- In particular, equality with a ballot means this acceptor has already
    -- replied or voted there. The progress proof uses this fact.
    intro a b promised
    have liftOrigin (h : Replied s a b ∨ Voted s a b) :
        Replied (s.advance e) a b ∨ Voted (s.advance e) a b := by
      rcases h with ⟨p, reply⟩ | ⟨v, vote⟩
      · exact Or.inl ⟨p, State.has_old reply⟩
      · exact Or.inr ⟨v, State.has_old vote⟩
    cases e <;> try exact liftOrigin (old.promiseOrigin a b promised)
    case promise target k previous =>
      by_cases same : a = target
      · subst a
        have eq : k = b := by simpa [State.advance] using promised
        subst b
        exact Or.inl ⟨previous, State.has_new s _⟩
      · exact liftOrigin (old.promiseOrigin a b (by
          simpa [State.advance, same] using promised))
    case accept target k value =>
      by_cases same : a = target
      · subst a
        have eq : k = b := by simpa [State.advance] using promised
        subst b
        exact Or.inr ⟨value, State.has_new s _⟩
      · exact liftOrigin (old.promiseOrigin a b (by
          simpa [State.advance, same] using promised))

/-- A reply keeps its original snapshot. Every vote below the reply ballot was
already covered by the snapshot, because lower votes are blocked afterwards. -/
structure ReplyFacts (s : State n Value) : Prop where
  bound : ∀ a b previous, s.Has (.promise a b previous) →
    ∃ p, s.promised a = some p ∧ b ≤ p
  snapshot : ∀ a b k v, s.Has (.promise a b (some (k, v))) →
    k < b ∧ s.Has (.accept a k v)
  covers : ∀ a b previous j v, s.Has (.promise a b previous) →
    s.Has (.accept a j v) → j < b → ∃ k w, previous = some (k, w) ∧ j ≤ k

private theorem ReplyFacts.advance {s : State n Value} {e : Event n Value}
    (acceptor : AcceptorFacts s) (old : ReplyFacts s) (legal : Legal s e) :
    ReplyFacts (s.advance e) := by
  constructor
  · intro a b previous reply
    rcases (State.has_advance s e _).1 reply with new | past
    · subst e
      exact ⟨b, by simp [State.advance], Nat.le_refl b⟩
    · obtain ⟨p, promised, bound⟩ := old.bound a b previous past
      obtain ⟨k, updated, grows⟩ := promise_nondecreasing legal promised
      exact ⟨k, updated, Nat.le_trans bound grows⟩
  · intro a b k v reply
    rcases (State.has_advance s e _).1 reply with new | past
    · subst e
      -- Read the prior vote from the actual acceptor field. The strict
      -- prepare guard puts its ballot below the ballot of this reply.
      have vote := acceptor.latestVote a k v legal.2.2.symm
      obtain ⟨p, promised, bound⟩ := acceptor.voteBound a k v vote
      exact ⟨Nat.lt_of_le_of_lt bound (legal.2.1 p promised), State.has_old vote⟩
    · obtain ⟨below, vote⟩ := old.snapshot a b k v past
      exact ⟨below, State.has_old vote⟩
  · intro a b previous j v reply vote lower
    rcases (State.has_advance s e _).1 reply with newReply | pastReply
    · subst e
      rcases (State.has_advance s _ _).1 vote with impossible | pastVote
      · cases impossible
      · obtain ⟨k, w, latest, bound⟩ := acceptor.latestCovers a j v pastVote
        exact ⟨k, w, legal.2.2.trans latest, bound⟩
    · rcases (State.has_advance s e _).1 vote with newVote | pastVote
      · subst e
        -- A new vote below an old promise is impossible: the acceptor has
        -- a local promise at least `b`, and Phase 2 requires at most `j`.
        obtain ⟨p, promised, bound⟩ := old.bound a b previous pastReply
        have allowed : p ≤ j := legal.2.1 p promised
        exact (Nat.not_le_of_lt lower (Nat.le_trans bound allowed)).elim
      · exact old.covers a b previous j v pastReply pastVote lower

/-- Provenance follows the chain from learner to votes, to proposals, to
submissions. Each issued proposal also retains its Phase 1 justification. -/
structure MessageFacts (s : State n Value) : Prop where
  prepareInput : ∀ b v, s.Has (.prepare b v) → Submitted s v
  issueInput : ∀ b v, s.Has (.issue b v) → Submitted s v
  issueCertificate : ∀ b v, s.Has (.issue b v) →
    ∃ fallback q, Majority q ∧ ∃ report, Reports s b q report ∧ Selection q report fallback v
  issueUnique : ∀ b v w, s.Has (.issue b v) → s.Has (.issue b w) → v = w
  voteIssued : ∀ a b v, s.Has (.accept a b v) → s.Has (.issue b v)
  learnChosen : ∀ l b v, s.Has (.learn l b v) → Chosen s b v

private theorem MessageFacts.advance {s : State n Value} {e : Event n Value}
    (reply : ReplyFacts s) (old : MessageFacts s) (legal : Legal s e) :
    MessageFacts (s.advance e) := by
  constructor
  · intro b v prepare
    rcases (State.has_advance s e _).1 prepare with new | past
    · subst e
      exact State.has_old legal.1
    · exact State.has_old (old.prepareInput b v past)
  · intro b v issue
    rcases (State.has_advance s e _).1 issue with new | past
    · subst e
      obtain ⟨fallback, prepare, q, _, report, replies, selection⟩ := legal.2
      rcases selection with ⟨same, _⟩ | ⟨a, k, member, recorded, _⟩
      · rw [same]
        exact State.has_old (old.prepareInput b fallback prepare)
      · -- An adopted value came from a real earlier vote. Its prior issue
        -- already had a submitted input by the induction hypothesis.
        have response := replies a member
        rw [recorded] at response
        have vote := (reply.snapshot a b k v response).2
        exact State.has_old (old.issueInput k v (old.voteIssued a k v vote))
    · exact State.has_old (old.issueInput b v past)
  · intro b v issue
    -- In either case the certificate's replies persist. Only its source
    -- differs: a new issue's guard, or an old issue's saved justification.
    have source : ∃ fallback q, Majority q ∧ ∃ report,
        Reports s b q report ∧ Selection q report fallback v := by
      rcases (State.has_advance s e _).1 issue with new | past
      · subst e
        obtain ⟨fallback, _, q, majority, report, reports, selection⟩ := legal.2
        exact ⟨fallback, q, majority, report, reports, selection⟩
      · exact old.issueCertificate b v past
    obtain ⟨fallback, q, majority, report, reports, selection⟩ := source
    exact ⟨fallback, q, majority, report, fun a member => State.has_old (reports a member),
      selection⟩
  · intro b v w hv hw
    rcases (State.has_advance s e _).1 hv with newV | oldV
    · subst e
      rcases (State.has_advance s _ _).1 hw with newW | oldW
      · cases newW
        rfl
      · exact (legal.1 ⟨w, oldW⟩).elim
    · rcases (State.has_advance s e _).1 hw with newW | oldW
      · subst e
        exact (legal.1 ⟨v, oldV⟩).elim
      · exact old.issueUnique b v w oldV oldW
  · intro a b v vote
    rcases (State.has_advance s e _).1 vote with new | past
    · subst e
      exact State.has_old legal.1
    · exact State.has_old (old.voteIssued a b v past)
  · intro l b v learned
    rcases (State.has_advance s e _).1 learned with new | past
    · subst e
      exact Chosen.transport legal.1 (fun _ => State.has_old)
    · exact (old.learnChosen l b v past).transport (fun _ => State.has_old)

/-- The invariant bundles facts established together by induction on steps. -/
structure Invariant (s : State n Value) : Prop where
  acceptor : AcceptorFacts s
  reply : ReplyFacts s
  message : MessageFacts s

private theorem invariant_initial : Invariant (State.initial : State n Value) := by
  -- An empty history has no messages. Both acceptor fields start empty.
  constructor
  · constructor
    · intro _ _ _ latest
      cases latest
    · intro _ _ _ vote
      exact (State.has_initial _ vote).elim
    · intro _ _ _ vote
      exact (State.has_initial _ vote).elim
    · intro _ _ promised
      cases promised
  · constructor
    · intro _ _ _ reply
      exact (State.has_initial _ reply).elim
    · intro _ _ _ _ reply
      exact (State.has_initial _ reply).elim
    · intro _ _ _ _ _ reply
      exact (State.has_initial _ reply).elim
  · constructor
    · intro _ _ prepare
      exact (State.has_initial _ prepare).elim
    · intro _ _ issue
      exact (State.has_initial _ issue).elim
    · intro _ _ issue
      exact (State.has_initial _ issue).elim
    · intro _ _ _ issue
      exact (State.has_initial _ issue).elim
    · intro _ _ _ vote
      exact (State.has_initial _ vote).elim
    · intro _ _ _ learned
      exact (State.has_initial _ learned).elim

private theorem Invariant.advance {s : State n Value} {e : Event n Value}
    (old : Invariant s) (legal : Legal s e) : Invariant (s.advance e) :=
  ⟨old.acceptor.advance legal, old.reply.advance old.acceptor legal,
    old.message.advance old.reply legal⟩

/-- Every reachable state satisfies the invariant, regardless of the schedule. -/
theorem invariant {s : State n Value} (reached : Reachable s) : Invariant s := by
  induction reached with
  | initial => exact invariant_initial
  | step _ step ih =>
    rw [step.result]
    exact ih.advance step.legal

/-- Read any one vote from a chosen certificate and trace it to its issued request. -/
theorem chosen_issued {s : State n Value} (facts : Invariant s) {b : Ballot} {v : Value}
    (chosen : Chosen s b v) : s.Has (.issue b v) := by
  obtain ⟨q, majority, votes⟩ := chosen
  obtain ⟨a, member, _⟩ := majority_intersects majority majority
  exact facts.message.voteIssued a b v (votes a member)

/-- If `c` was chosen, every issued higher ballot `b` carries the same value. -/
theorem issue_preserves_chosen {s : State n Value} (facts : Invariant s)
    {c : Ballot} {w : Value} (chosen : Chosen s c w) (b : Ballot) :
    ∀ v, s.Has (.issue b v) → c < b → v = w := by
  -- Strong induction gives the theorem at *every* smaller ballot. The
  -- largest reported ballot can be anywhere between the two ballots here.
  refine Nat.strongRecOn
    (motive := fun k => ∀ v : Value, s.Has (.issue k v) → c < k → v = w) b ?_
  intro higherBallot ih v issue higher
  obtain ⟨votes, voteMajority, chosenVotes⟩ := chosen
  obtain ⟨fallback, q, promiseMajority, report, replies, selection⟩ :=
    facts.message.issueCertificate higherBallot v issue
  obtain ⟨a, inVotes, inReplies⟩ := majority_intersects voteMajority promiseMajority
  -- The intersection acceptor voted at `c` and sent a Phase 1 reply at `b`.
  -- Its reply must describe some acceptance at ballot `j ≥ c`.
  obtain ⟨j, x, covered, c_le_j⟩ := facts.reply.covers a higherBallot (report a) c w
    (replies a inReplies) (chosenVotes a inVotes) higher
  rcases selection with ⟨_, empty⟩ | ⟨sender, k, member, selected, maximum⟩
  · -- This contradicts the branch in which every report was empty.
    have emptyResult := empty a inReplies
    rw [covered] at emptyResult
    cases emptyResult
  · have c_le_k := Nat.le_trans c_le_j (maximum a j x inReplies covered)
    have response := replies sender member
    rw [selected] at response
    obtain ⟨k_lt_b, vote⟩ := facts.reply.snapshot sender higherBallot k v response
    have source := facts.message.voteIssued sender k v vote
    -- At the same ballot, issue uniqueness applies. Above it, apply the
    -- induction hypothesis to the earlier issue that supplied this value.
    rcases Nat.eq_or_lt_of_le c_le_k with same | lower
    · subst k
      exact facts.message.issueUnique c v w source
        (facts.message.voteIssued a c w (chosenVotes a inVotes))
    · exact ih k k_lt_b v source lower

/-- Any two chosen values in a reachable state are equal. The ballots may differ. -/
theorem agreement {s : State n Value} (reached : Reachable s) {b c : Ballot}
    {v w : Value} (first : Chosen s b v) (second : Chosen s c w) : v = w := by
  have facts := invariant reached
  have vi := chosen_issued facts first
  have wi := chosen_issued facts second
  rcases Nat.lt_trichotomy b c with lower | equal | higher
  · exact (issue_preserves_chosen facts first c w wi lower).symm
  · subst c
    exact facts.message.issueUnique b v w vi wi
  · exact issue_preserves_chosen facts second b v vi higher

/-- Every chosen value originated in a client submission. -/
theorem validity {s : State n Value} (reached : Reachable s) {b : Ballot} {v : Value}
    (decision : Chosen s b v) : Submitted s v :=
  (invariant reached).message.issueInput b v (chosen_issued (invariant reached) decision)

/-- A learner can only record a value with a quorum certificate. -/
theorem learned_chosen {s : State n Value} (reached : Reachable s) {l : Learner} {v : Value}
    (learned : Learned s l v) : ∃ b, Chosen s b v := by
  obtain ⟨b, notice⟩ := learned
  exact ⟨b, (invariant reached).message.learnChosen l b v notice⟩

/-- Once a value is chosen, later states still contain its majority certificate. -/
theorem Execution.chosen_persists (run : Execution n Value) {i j : Nat} (order : i ≤ j)
    {b : Ballot} {v : Value} (chosen : Chosen (run.state i) b v) : Chosen (run.state j) b v :=
  chosen.transport (fun _ => run.event_persists order)

/-- A learner's recorded decision is visible in all later states. -/
theorem Execution.learned_persists (run : Execution n Value) {i j : Nat} (order : i ≤ j)
    {l : Learner} {v : Value} (learned : Learned (run.state i) l v) : Learned (run.state j) l v := by
  obtain ⟨b, recorded⟩ := learned
  exact ⟨b, run.event_persists order recorded⟩

/-- The trace form checks agreement even when the two observations occur at
    different times and refer to different learners. -/
theorem Execution.learned_agreement (run : Execution n Value) {i j : Nat}
    (order : i ≤ j) {l m : Learner} {v w : Value}
    (earlier : Learned (run.state i) l v) (later : Learned (run.state j) m w) : v = w := by
  obtain ⟨_, firstChosen⟩ := learned_chosen (run.reachable j)
    (run.learned_persists order earlier)
  obtain ⟨_, secondChosen⟩ := learned_chosen (run.reachable j) later
  exact agreement (run.reachable j) firstChosen secondChosen

end Paxos
