# T1 checkpoint — finite twisted complex of complexes over a ring

## Deliverable

`AInfinityComodules/TwistedComplex/Basic.lean`:

- `TwistedComplexData R n`: `n : ℕ`, graded modules `mod i p` with
  differentials `d i p` (`d_sq`), strictly lower-triangular degree-one
  maps `δ i j p` (`tri : i ≤ j → δ i j p = 0`), Maurer–Cartan `mc`.
- `totalDiff R T p`: `D = d + δ` as a linear map.
- `totalDiff_sq`: `D (p+1) ∘ D p = 0`, proved by expanding and
  regrouping into one `mc` instance per `i : Fin n`
  (double-sum swap via `Finset.sum_comm`).
- `totalComplex`: packaging as `CochainComplex (ModuleCat R) ℤ`
  via `CochainComplex.of`.

## Kernel check (2026-12-11)

`lean AInfinityComodules/TwistedComplex/Basic.lean` against Tau Ceti's
prebuilt oleans (`LEAN_PATH` into `tau-ceti/.lake`): clean, no errors,
no warnings, no `sorry`.

`#print axioms TwistedComplexData.totalDiff_sq` →
`[propext, Classical.choice, Quot.sound]` (standard axioms only).

Full `lake build` in the repo's own workspace: pending (needs
`lake update` to fetch Mathlib at the pinned rev, then build the
transitive closure from scratch). Lake setup: `lean-toolchain`
(`v4.36.0-rc2`, = Tau Ceti), `lakefile.toml` with Mathlib pinned to
Tau Ceti's manifest rev `1b1ccf4…` plus `TauCeti` via `path = ../tau-ceti`.

## Signs pinned (for T3)

- Hom-differential on degree-one maps: `dHom φ = d ∘ φ + φ ∘ d`, so
  `mc` is the Keller-order equation `d δ + δ ∘ δ = 0`.
- Matches `TauCeti.DGTwistedObject`: MC `d δ = dgComp δ δ`, i.e.
  Keller `d δ + δ ∘ δ = 0`; `tri` matches `IsOneSided` with
  `level = id` (entries vanish for `i ≤ j`).

## Gaps / notes

- `docs/coordination.md`, `docs/survey-tauceti-ainfinity.md`,
  `docs/aal-definitions.md` named in the task brief do not exist in
  this repo (only `docs/roadmap.md`); T1 was built from the roadmap
  plus direct reads of Tau Ceti's `DG/Twisted/` sources.
- T1 models complexes concretely (graded modules + `d_sq`), not via
  Mathlib `HomologicalComplex` maps; the `totalComplex` packaging is
  the interface point for downstream use.
- `Classical.choice` in the axiom list comes from the Mathlib
  big-operator / linear-algebra lemmas used; no `sorryAx`.
