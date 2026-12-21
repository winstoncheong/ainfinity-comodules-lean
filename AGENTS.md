# Agent protocol

- Chunked work only: small, kernel-checked increments; state and
  checkpoints committed under `docs/` so any session can resume.
- Every Lean file must compile against the pinned Tau Ceti / Mathlib
  before commit. No `sorry` on main; sorries live on branches with an
  issue naming the gap.
- Statement fidelity is the review criterion: definitions must match
  Anno–Arkhipov–Logvinenko (arXiv:2303.11826) and the
  Anno–Logvinenko papers, with paper references in docstrings.
- Commits: author = model (`<model-id> (<provider>) <<model-id>@<provider>.local>`),
  committer Winston Cheong <2002407+winstoncheong@users.noreply.github.com>,
  trailer `Model: <provider>/<model-id>, Harness: <harness>, Thinking: <level>`.
- Work on `agent/<slug>` branches, land via PR. No force-push.
- Markdown math must render on GitHub: no paper-preamble macros
  (\nodA, \infbar, ...), no \operatorname, no \tag. Expand to standard
  commands; use \mathrm{...} for operators and \text{(label)} for
  equation labels. (Learned 2026-12-10, PRs #9/#10.)
- Use GitHub backtick math: inline $`...`$ and fenced ```math blocks.
  Plain $...$ lets Markdown eat underscores/asterisks and turns \,
  into commas. (Learned 2026-12-10, PR #12.)
