# Single-decree Paxos in Lean 4

This project formalizes the two phases of Paxos for one decision. The proofs
cover any finite number of acceptors, any client value type, and all
interleavings of legal protocol steps. A separate theorem proves termination
when a distinguished ballot can make progress through a live majority.

## Build and check the proofs

Install Lean through [Elan](https://lean-lang.org/install/). The `lean-toolchain`
file selects Lean 4.36.0. There are no third-party Lean dependencies.

```sh
lake build
lake check
```

`lake build` checks the model, proofs, and example traces. The root module
prints the axioms used by the main theorems. `lake check` also replays the
project's exported declarations through Lean's kernel and checks that they
use only Lean's standard axioms.

## Reading order

1. [Model](Paxos/Model.lean) defines majority quorums, the messages, and the state
   machine. `Legal` gives the rule for each event. `State.advance` records the
   event and updates the acceptor, if it has one. `Step` requires both the rule
   and the exact update.
2. [Safety](Paxos/Safety.lean) proves three groups of facts that survive every
   legal step. The main proof intersects the earlier ballot's voting majority
   with the later ballot's promise majority. The shared acceptor's reply links
   the two ballots. Induction then traces the later value back through the
   greatest prior ballot in the later ballot's replies.
3. [Progress](Paxos/Progress.lean) defines weak fairness and proves that the
   live majority's individual actions accumulate into a decision. The same
   argument accounts for a learner that already decided at another ballot.
4. [Examples](Paxos/Examples.lean) checks a takeover with three acceptors, a
   delayed request that is refused, and a run that remains idle after a client
   submits a value.

If you're new to Lean, read `P → Q` as “given a proof of `P`, prove `Q`,” `∀` as
“for every,” and `∃` as “there exists.” A `by` block proves the pending goal one
step at a time. `intro` brings a premise into scope, `obtain` pulls out the
witness and proof from an existence claim, and `cases` separates possibilities.
`rw` substitutes equals for equals, `simp` simplifies by known equations, and
`omega` proves linear arithmetic goals. In VS Code with the Lean extension,
place the cursor after a tactic to see the remaining goals in Lean Infoview.

## Guarantees

| Lean theorem | Meaning |
| --- | --- |
| `Paxos.agreement` | Any two values chosen by majorities in the same reachable state are equal. The history preserves earlier votes, so this covers decisions made at different times. |
| `Paxos.validity` | A chosen value originated in a client submission. |
| `Paxos.learned_chosen` | Every recorded learner decision has a majority certificate. |
| `Paxos.Execution.learned_agreement` | Two learners that decide at different times in one execution record the same value. |
| `Paxos.conditional_termination` | Under the progress assumptions, the designated ballot is eventually chosen and the designated learner records its value. |

A ballot uniquely identifies an attempt, so proposers can compete by starting
different ballots. Messages in the model are sent events in a permanent
history. An action receives a message by using it from that history. This allows
delay, reordering, and omission, with repeated deliveries that have no protocol
effect represented by idle steps. Acceptor state is durable, membership is
fixed, and roles follow the transition rules. A stopped participant can be
represented by scheduling no more actions for it.

For termination, the chosen suffix starts with a submitted input and an unused
ballot above every promise in a strict majority. That majority receives no
successful higher-ballot prepare or accept actions on the suffix. Weak fairness
schedules each required action if it remains enabled continuously. Leader
election and persistence across state loss are outside the model.

The protocol follows Leslie Lamport's [*Paxos Made Simple*](https://lamport.azurewebsites.net/pubs/paxos-simple.pdf).
