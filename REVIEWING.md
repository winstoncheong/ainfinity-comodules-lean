# Reviewing this project (for Winston)

You are the reviewer of record. Agents (dispatched by Muse as orchestrator)
write code and docs on `agent/<task>` branches and open pull requests.
Nothing merges without passing the checks below. Your scarce resource is
mathematical judgement, so the protocol is built to spend it only there.

## What only you can do

1. **Statement fidelity.** Does each Lean definition/theorem actually say
   what the paper says? Check sign conventions, grading conventions,
   variance (left vs right, co- vs contra-), and whether hypotheses were
   silently strengthened or dropped. The kernel cannot catch a faithfully
   proved wrong statement.
2. **Scope and naming rulings.** What belongs in this repo, what things are
   called, and how the work is described publicly.
3. **Go / no-go on waves.** Whether the next chunk of work is worth doing.

## What you do not need to do

- Check proofs line by line. The Lean kernel does that; agents must report
  `lake env lean` / `lake build` results and `#print axioms` output, and
  Muse re-verifies before merge.
- Chase formatting, lakefile conflicts, rebases, or CI. That is the
  orchestrator's job.
- Read every line of survey/paper-pass docs. Skim the flagged questions;
  those are written for you.

## The review queue cap

At most about **3 items** await your review at once (across this repo and
the notes repo's `review-queue.md`). If the queue is full, agents do
verification and maintenance instead of producing more review-needing work.
Muse keeps the queue current; you just work it down when you choose.

## How to review an item

Each PR description should state, up front:

- **What to look at**: the specific definitions/statements needing your
  fidelity check, with paper references (arXiv id + definition/theorem
  number).
- **Flagged questions**: anything the agent was unsure about, as explicit
  questions.
- **Verification**: build result, `sorry`/`admit` scan, `#print axioms`.

Your options on each item: approve, request changes (comment on the PR;
the agent refines on the same branch), or park it. A short comment is
enough — "sign convention wrong, see Keller p. X" is a complete review.

## Current queue (wave 2, 2026-12-10)

1. **PR #4 — bar paper pass** (docs): skim the 7 flagged fidelity
   questions; ruling needed on "bar module" terminology, since
   Anno–Logvinenko define no standalone bar-module object.
2. **PR #5 — C1 DG coalgebra carrier** (Lean): check the `DGCoalgebra`
   definition against the intended notion — signed co-Leibniz and counit
   compatibility are the fidelity-critical parts.
3. **T1 twisted complexes** (branch `agent/t1-twisted-complex`, PR after
   integration): check the Maurer–Cartan equation's sign/order convention
   against Keller and Tau Ceti's `DGTwistedObject`.

Integration (reconciling the duplicated project skeleton, rebasing,
independent build verification, merging in dependency order) is Muse's
job and happens only on your go.
