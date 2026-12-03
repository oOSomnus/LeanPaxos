import Paxos.Examples

/-! Import this module for the model, the safety and progress theorems, and the examples. -/

-- The output exposes each public proof's trusted axioms for review.
#print axioms Paxos.agreement
#print axioms Paxos.validity
#print axioms Paxos.Execution.learned_agreement
#print axioms Paxos.conditional_termination
