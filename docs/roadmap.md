# Roadmap: twisted complexes and A-infinity comodules

Design + survey document for the `ainfinity-comodules-lean` project.
Goal: formalize, in Lean 4 on top of Tau Ceti + Mathlib,

1. twisted complexes,
2. A-infinity comodule definitions,
3. bar module / bar category constructions,
4. first theorems from Anno–Logvinenko,

with statement fidelity to R. Anno, S. Arkhipov, T. Logvinenko,
*A-infinity (co)algebras and (co)modules in monoidal DG categories*
(arXiv:2303.11826), and to the Anno–Logvinenko program on bar
categories and the derived module–comodule equivalence (toward a DG
Barr–Beck construction). Every Lean chunk below must compile against
the pinned Tau Ceti / Mathlib before commit; no `sorry` on main.

## 0. What Tau Ceti already has (survey, December 2026)

Tau Ceti's A-infinity tree is the foundation. The directly relevant
pieces, all under `TauCeti/`, are:

- **A-infinity algebras** (`Algebra/Homology/AInfinity/Algebra.lean`,
  `.../Coderivation.lean`, `.../Stasheff.lean`): uncurved nonunital
  `A∞` algebras as operations `m n` of degree `2 - n` whose suspended
  Taylor map extends to a square-zero degree-one coderivation of the
  reduced tensor coalgebra. Sign convention is pinned and documented:
  degree-`-1` suspension (Getzler–Jones / Keller), Leibniz sign
  `(-1)^|a|` in arity two, ordinary associativity in arity three when
  `m₃` vanishes (`Stasheff.lean`).
- **Bar construction for algebras** (`.../Algebra/BarDifferential.lean`,
  `.../Algebra/CoaugmentedBar.lean`, `.../Algebra/CompletedBar.lean`):
  the bar differential and coaugmented / completed variants.
- **Right A-infinity modules** (`.../Module/Right/Basic.lean`,
  `.../Module/Right/Category.lean`, `.../Module/Right/DGCategory.lean`,
  `.../Module/Right/Hom/`, `.../Module/Right/Transfer.lean`,
  `.../Module/Right/Yoneda.lean`, `.../Module/Right/Free.lean`,
  `.../Module/Right/MinimalModel.lean`): stored on the **cofree bar
  comodule** `sM ⊗ Tᶜ(sA)` as a degree-one square-zero coderivation
  over the bar differential; morphisms are bar-comodule maps;
  `AInfinityRightModuleCat` bundles modules over a fixed algebra with
  a DG enrichment. Bimodules live in `.../Bimodule/`.
- **Tensor coalgebra toolkit** (`LinearAlgebra/TensorCoalgebra/`):
  graded coderivations, Taylor components, coaugmented/completed
  versions, conilpotence, filtrations — plus Mathlib-level ordinary
  (co)module theory (`Algebra/Coalgebra/Comodule/`, incl. cofree
  comodules and `Comodule.Hom.cofreeLift`, which the A-infinity module
  files build on).
- **Twisted objects in DG categories**
  (`CategoryTheory/DG/Twisted/`): `DGTwistedObject` (a pair `(X, δ)`
  with the Maurer–Cartan equation), Hom complexes with twisted
  differential, and crucially `OneSided.lean`: one-sided twisted
  objects over the additive/shift closure = Bondal–Kapranov one-sided
  twisted complexes, forming the pretriangulated envelope with
  triangulated `H⁰` (`isTriangulated_oneSided`).
- **Twisted complexes of DG modules, Floer style**
  (`Algebra/Homology/DG/Twisted/`, from `Cocycle.lean` through
  `Complex.lean`, `Equivalence.lean`, spectral-sequence files,
  `RowFinite/`): `twistedCochainComplex` with differential
  `D(α ⊗ x) = dM α ⊗ x + (-1)^|α| Σ_y (α · m x y) ⊗ y` for a twisting
  cocycle/matrix, following Barraud–Damian–Humilière–Oancea.

### Does Tau Ceti have bar modules / bar categories already?

**No.** A source-wide search over `TauCeti/` for
`BarModule | BarCategory | bar_module | bar_category` returns no
matches. What exists under a similar name is infrastructure this
project reuses, not the Anno–Logvinenko definitions:

| What we need (Anno–Logvinenko sense) | Closest Tau Ceti neighbour | Gap |
|---|---|---|
| A-infinity coalgebras / comodules (arXiv:2303.11826) | `AInfinityAlgebra`, `AInfinityRightModule` (algebra side only); ordinary `Comodule.*` coalgebra theory | dualize the bar-coderivation pattern to the cobar / comodule side |
| Bar modules, bar category | cofree bar comodules `sM ⊗ Tᶜ(sA)` as *carriers* of modules (`Transfer.lean`, `Yoneda.lean`) | carriers exist; the bar-module structure and the category itself do not |
| Twisted complexes (project phase 1) | `DGTwistedObject` + one-sided envelope; Barraud-style `twistedCochainComplex` | general DG twisted objects exist; the concrete finite twisted complex of (A-infinity) modules over a ring, as a stepping stone, does not |

## 1. Phase 1 — Twisted complexes

**Rationale.** The README lists twisted complexes as groundwork
"absent from Lean as of December 2026". The survey refines that: the
*fully general* DG versions exist in Tau Ceti, so Phase 1 is (a) reuse
them where possible and (b) build the *concrete, checkable* finite
twisted complex this project actually needs downstream, with a bridge
lemma to the general theory.

- **T1. Finite twisted complex of complexes over a ring.**
  Data: `n : ℕ`, complexes `C i`, maps
  `δ i j : C i ⟶ C j` of degree 1 vanishing for `i ≤ j`
  (strictly lower-triangular), Maurer–Cartan equation
  `d δ + δ d + δ² = 0` componentwise. Total complex with
  `D = d + δ`, `D² = 0`. Kernel check: `D ^ 2 = 0` from MC.
  Depends on: Mathlib `HomologicalComplex` only.
- **T2. Filtered / spectral-sequence interface.**
  The lower-triangular shape gives a finite filtration; expose the
  associated graded and the `E₁` page hooks so Phase 4 convergence
  arguments can attach. Depends on: T1.
  (Tau Ceti's `DG/Twisted/SpectralSequence/` is the model and the
  reuse target at DG generality.)
- **T3. Bridge to `DGTwistedObject`.**
  Embed T1 objects as one-sided twisted objects over the DG category
  of complexes (`IsOneSided` with `level = index`), transporting
  `D² = 0`. This pins our signs against Tau Ceti's once and for all.
  Depends on: T1, Tau Ceti `DG/Twisted/OneSided`.
- **T4 (optional, deferrable). Twisted complexes of A-infinity
  modules.** Same shape with `AInfinityRightModule` coefficients;
  needed only when Phase 3/4 proofs demand it. Depends on: T1, Phase 2.

**Phase exit criterion:** T1–T3 compile; `D² = 0` and the one-sided
embedding are kernel-checked.

## 2. Phase 2 — A-infinity comodule definitions

**Rationale.** Dualize Tau Ceti's proven module pattern
(`Module/Right/Basic.lean` stores a module as a square-zero
coderivation on the cofree bar comodule) to the comodule side,
following arXiv:2303.11826. Concrete-first: comodules over a
coaugmented DG coalgebra in `R`-modules; monoidal-DG-category
generality comes later.

- **C1. DG coalgebra carrier.**
  Package a coaugmented DG coalgebra: graded coalgebra
  `Tᶜ(sA)`-style carrier + square-one-zero differential compatible
  with comultiplication (dual of the bar differential). Reuse
  `TensorCoalgebra` gradings/filtrations. Depends on: Tau Ceti
  `CoaugmentedBar`, `LinearAlgebra/TensorCoalgebra`.
- **C2. A-infinity comodule (suspended bar form).**
  Mirror of `AInfinityRightModule`: a graded coaction plus a
  degree-one square-zero differential on the cofree comodule,
  co-Leibniz law with the Koszul sign of C1's differential crossing
  the comodule factor. Taylor-component extensionality lemma
  (dual of the module file's "coderivations determined by counit
  component"). Depends on: C1.
- **C3. Comodule maps, category, DG enrichment.**
  Mirror of `Module/Right/Hom/Basic.lean`,
  `Module/Right/Category.lean`, `Module/Right/DGCategory.lean`:
  comodule maps as commuting-with-coaction maps, bundled category,
  Hom complexes. Depends on: C2.
- **C4. Unsuspended (Stasheff-style) presentation + `ofStasheff`.**
  Dual of `AInfinityAlgebra.ofStasheff`/`stasheff`: co-operations with
  explicit co-Stasheff identities, equivalence with C2. Depends on: C2,
  Tau Ceti `Stasheff.lean` (signs must match its pinned convention).

**Phase exit criterion:** C1–C4 compile; the suspended/unsuspended
equivalence is kernel-checked; every definition carries an
arXiv:2303.11826 section reference in its docstring.

## 3. Phase 3 — Bar module / bar category constructions

**Rationale.** The Anno–Logvinenko layer: resolve modules by bar-type
objects and organize them into the bar category. Exact statements
need a dedicated paper-reading pass (see risks); the chunks below are
shaped by the standard pattern (bar resolution → category of bar
resolutions → comparison functor), to be tightened against the papers
before coding.

- **B1. Bar resolution as comodule.**
  For an `A∞`-module `M`, its bar construction with the bar
  differential is a comodule over the bar DG coalgebra (C1):
  coaction from deconcatenation, differential compatibility.
  Depends on: C1–C3, Tau Ceti `Module/Right/*`.
- **B2. Bar modules.**
  The Anno–Logvinenko bar-module structure on such resolutions
  (extra structure beyond plain comodule — precise axioms TBD in the
  paper pass). Depends on: B1.
- **B3. The bar category.**
  Category of bar modules with bar maps; DG enrichment; the
  comparison functor from `AInfinityRightModuleCat`.
  Depends on: B2, C3.
- **B4. Cobar dual (as needed).**
  If Phase 4 theorems need the cobar side, mirror B1–B3 for
  cobar/algebra directions. Depends on: B3.

**Phase exit criterion:** B1–B3 compile; every axiom tagged with its
paper reference; open fidelity questions logged as issues, not
papered over.

## 4. Phase 4 — First theorems from Anno–Logvinenko

Candidate targets, in dependency order (final selection after the
paper pass in Phase 3):

- **H1. Acyclicity / resolution lemma.**
  The bar resolution (B1) is acyclic (contracting homotopy — note
  Tau Ceti already has this pattern: `barContraction` for the free
  module in `Module/Right/Transfer.lean` and the `Yoneda.lean`
  contracting homotopy via strict-unit prepending). Depends on: B1.
- **H2. Bar–cobar / module–comodule comparison.**
  The comparison functor (B3) induces the derived
  module–comodule equivalence (first half: fully faithfulness or the
  unit/counit quasi-isomorphism, whichever the papers establish
  first). Depends on: B3, H1.
- **H3. Toward DG Barr–Beck.**
  Monadicity/comonadicity statement for the bar–cobar adjunction in
  the form closest to the Anno–Logvinenko program. Depends on: H2.

**Phase exit criterion:** H1 compiles with a kernel-checked
contracting homotopy; H2/H3 statements match the papers verbatim
(fidelity review by Winston).

## Cross-cutting risks and conventions

1. **Sign conventions.** Highest technical risk. Tau Ceti pins the
   degree-`-1` suspension Getzler–Jones/Keller convention
   (`(-1)^|a|` Leibniz, `Stasheff.lean`). All comodule/co-Stasheff
   signs must be derived by duality from that file, never invented;
   T3's bridge lemma is the tripwire: if our MC signs disagree with
   `DGTwistedObject`, Phase 1 fails loudly and early, which is the
   point.
2. **Universe levels.** Follow the existing pattern
   (`universe uR uA uM`; carriers in distinct universes, operations
   polymorphic). New files must not force `Type` into one universe;
   the C2/C3 mirror makes this checkable by direct comparison with
   `Module/Right/*`.
3. **DG-category generality vs. concrete complexes over a ring.**
   Decision: **concrete first**. Every phase starts over
   `CommRing R` + modules/complexes (T1, C1, B1) and only then
   generalizes toward monoidal DG categories (the 2303.11826 setting).
   Rationale: kernel-checkable steps sooner; the general statements
   need Mathlib DG-category infrastructure that may itself need
   extending (a known-unknown — log as issues when hit).
4. **Statement fidelity.** Per AGENTS.md: definitions match the
   papers, docstrings cite sections. Phase 3/4 chunks may not be
   coded until their paper references are pinned; the required
   paper pass is itself a tracked chunk (B0, see below).
5. **Dependency drift.** Tau Ceti moves fast; every Lean file compiles
   against the pinned checkout recorded at commit time, and toolchain
   is `leanprover/lean4:v4.36.0-rc2` (Tau Ceti, Dec 2026). Re-pin
   deliberately, never silently.
6. **Chunk discipline.** One Lean file per chunk where possible,
   mirroring Tau Ceti's one-concept-per-file layout; `docs/` holds
   the checkpoint log so any session can resume.

## Recommended first three concrete chunks

| # | Chunk | File | Kernel check | Depends on |
|---|---|---|---|---|
| 1 | **B0. Paper pass (survey).** Pin the exact Anno–Logvinenko definitions/theorems: bar module axioms, bar category, and the H1–H3 statements, with section numbers. Writes `docs/bar-definitions.md`. No Lean; unblocks all of Phase 3/4. | `docs/bar-definitions.md` | n/a (review artefact; fidelity review by Winston) | this roadmap, library access |
| 2 | **T1. Finite twisted complex over a ring.** Data + MC equation + total differential + `D² = 0`. The first Lean file of the project; establishes lake setup against pinned Tau Ceti, universe/style conventions, and the sign tripwire for everything after. | `AInfinityComodules/Twisted/Basic.lean` (name TBD) | `totalDifferential_sq_zero` compiles, no `sorry` | Mathlib `HomologicalComplex` |
| 3 | **C1. DG coalgebra carrier.** Coaugmented DG coalgebra reusing `TensorCoalgebra` gradings + the bar differential's compatibility with comultiplication. First comodule-side Lean; validates the "dualize the module pattern" strategy before C2 commits to it. | `AInfinityComodules/Comodule/DGCoalgebra.lean` (name TBD) | differential-squared-zero + coderivation-compatibility lemmas compile | Tau Ceti `CoaugmentedBar`, `TensorCoalgebra` |

Order note: B0 runs first (it is pure reading and gates Phase 3
wording), T1 and C1 are independent of each other and can go in
parallel once the lake skeleton exists; T3 then pins T1's signs to
Tau Ceti's, and C2 mirrors the validated C1 pattern.
