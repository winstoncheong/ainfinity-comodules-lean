# Swarm coordination

Orchestrator: Muse (main chat). Agents: OpenCode sessions on Winston
Cheong's Go subscription. This file is the contract; the orchestrator
updates it, agents follow it.

## Isolation

- One clone per agent: `~/workspace/swarm-<agent>`. Never share a
  checkout. Never switch branches in another agent's clone.
- One branch per task: `agent/<slug>`, owned by exactly one agent.
- PRs land via orchestrator verification; agents never merge.

## Wave 1 (2026-12-10, complete)

| Agent | Model | Branch | Deliverable |
|---|---|---|---|
| ember | muse-ember-1.1-free | agent/survey-tauceti-api | docs/survey-tauceti-ainfinity.md |
| savant | subq-savant-1.4-free | agent/aal-definitions | docs/aal-definitions.md |
| contributor | muse-spark-1.3-contributor | agent/design-roadmap | docs/roadmap.md |

Integration order: survey + definitions first (facts), then roadmap
reconciled against both.

## Rules

- Checkpoint early: commit and push partial work; a pushed branch is
  the checkpoint, chat reports are not.
- Facts over guesses: names/signatures verified by grep or source;
  paper statements carry section references.
- Conflicts: if your work contradicts another agent's file, flag it in
  your PR description; do not edit their file.
- Free-model 429 (FreeUsageLimitError): report it; orchestrator
  re-routes to DeepSeek/Contributor.
- No `sorry` on main. Statement fidelity is the review criterion.
- VM restarts kill bridge/serve/pollers: orchestrator restarts the
  bridge, re-checks PR state on GitHub (the durable record), and
  re-dispatches only what is missing.
