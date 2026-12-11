# Bar-category statements — paper pass (Phase 3, B0)

Precise axioms/statements extracted for: **bar modules**, **the bar
category**, the **comparison functor**, and the **acyclicity/resolution
lemma**. No proofs, no Lean code. Every item carries the paper section /
equation it comes from, so Lean definitions can be checked line by line
against it.

## 0. Source papers (exact ids)

- **[AL21]** R. Anno, T. Logvinenko, *Bar category of modules and homotopy
  adjunction for tensor functors*, arXiv:**1612.09530** (v4, 2 Mar 2020;
  published IMRN 2021(2), 1353–1462, DOI 10.1093/imrn/rnaa066).
  All `§2–§4` references below are to v4 (= journal version).
  This is the source for §§1–7 of this note.
- **[AAL]** R. Anno, S. Arkhipov, T. Logvinenko, *A-infinity-structures in
  monoidal DG categories and strong homotopy unitality*,
  arXiv:**2303.11826**. This is the source for §8 (derived
  module–comodule equivalence). Note it has **three** authors, not two;
  see fidelity question F1.
- Companion: Anno–Logvinenko, *Unbounded twisted complexes*,
  arXiv:2303.11796 (twisted-complex language reused throughout).
- Classical reference: Lefèvre-Hasegawa, *Sur les A-infini-catégories*
  (Thèse); Keller [Kel94, §6.6] (origin of the bar-category idea, for
  compact generators).

> **F1 (authorship/numbering).** The task speaks of "the Anno–Logvinenko
> papers (bar categories, derived module–comodule equivalence)". The
> derived module–comodule equivalence (Thm 7.x, Thm 8.5) lives in **[AAL]**,
> which has Arkhipov as third co-author — there is no two-author AL paper
> containing it (the announced DG Barr–Beck sequel is unpublished as of
> Dec 2026). Moreover, theorem numbering in [AAL] §7–§8 drifts between
> arXiv versions (v1-style "Def 7.1.1 / Prop 7.1.2 / Thm 7.2.1" vs the
> v2 text's "Prop 7.2 / Thm 7.1 / Thm 8.4 / Thm 8.5"). Any Lean
> formalization must pin one arXiv version and quote statements, not
> numbers alone. The companion definitions file `docs/aal-definitions.md`
> already covers [AAL] §§3–7; §8 here adds only what the bar-category
> project needs.

## Ground hypotheses ([AL21] §2 preamble)

- Work over a **field** `k`; all categories are `k`-linear. Crucially,
  **Lemma 2.16 stops working when `k` is not a field**: DG-tensoring over
  `k` with the diagonal bimodule no longer produces a semi-free module,
  so A-infinity-tensoring with the diagonal is no longer a functorial
  semi-free resolution (§2.10) and A-infinity-quasi-isomorphisms need not
  be homotopy equivalences. Without `k` a field, `Modbar(A)` is still a
  well-defined pretriangulated DG category but **not** necessarily a
  DG-enhancement of `D(A)`.
- `A`, `B`, `C`, `D` denote (small) DG categories; `Mod-A` is the DG
  category of right `A`-modules (DG functors `A^opp → Mod-k`).
  `D(A)` = Verdier quotient `H⁰(Mod-A)/H⁰(Acyc(A))`; `Dc(-)` = compacts.
  A module/bimodule is **perfect** if its image in the derived category
  is compact; `A-perfect` / `B-perfect` are the levelwise versions for
  bimodules (§2.1). `A` also denotes the diagonal bimodule
  `ₐA_b = Hom_A(b, a)`.
- Twisted complexes are one-sided finite (Def 2.1) with condition
  `(-1)^j dα_ij + Σ_k α_kj ∘ α_ik = 0` — the **same sign** as AAL (2.1).
  Morphism differential: `dγ = (-1)^l d_A γ + Σ_m (β_lm ∘ γ − (−1)^p γ ∘
  α_mk)` (Def 2.2). `Pre-Tr(A)` = one-sided twisted complexes;
  `Mod-A` is strongly pretriangulated (§2.3).

---

## 1. The bar complex ([AL21] §2.11)

The technical heart of the paper. Key point: the bar construction on a
DG category `A` is viewed as a coalgebra in the monoidal category
`(A-Mod-A, ⊗_A, A)` of `A`-`A`-bimodules, not of `k`-`k`-bimodules.

- **Extended bar complex** (Def 2.23, (2.70)): `Ã ∈ A-Mod-A` is the
  convolution of `… → A^⊗ₖ3 → A^⊗ₖ2 → A̲ (deg 0)` with differentials
  `A^⊗(n+1) → A^⊗n` given by
  `Σ_{i=0}^{n-1} (−1)^{i+1} Id^⊗i ⊗ (2.1) ⊗ Id^⊗(n−i−1)`,
  where (2.1) is the composition map `A ⊗ₖ A → A`. Higher differentials
  are zero. `Ã` is **acyclic** as a `k`-`k`-DG-bimodule: contracting
  homotopy `a₁⊗…⊗aₙ ↦ 1⊗a₁⊗…⊗aₙ` of degree `−1`.
- **Bar complex** (Def 2.24, (2.71)–(2.72)): `Ā ∈ A-Mod-A` is the
  convolution of `… → A^⊗ₖ3 → A̲⊗ₖA̲ (deg 0)` with differentials
  `Σ_{i=0}^{n−1} (−1)^i Id^⊗i ⊗ (2.1) ⊗ Id^⊗(n−i−1)`.
  Underlying graded bimodule `⊕_{n≥2} A^⊗n[n−2]`; differential = natural
  differential on `A^⊗n` with overall sign `(−1)^{n+Σ_{j<i} deg a_j}`
  (2.73) plus the twisted-complex part
  `Σ_{i=1}^{n−1} (−1)^{i−1} a₁⊗…⊗aᵢaᵢ₊₁⊗…⊗aₙ` (2.74).
  The complex (2.71) is bounded above with free terms, so **`Ā` is
  semi-free**.
- **Canonical projection** (Def 2.25, (2.75)): `τ: Ā → A`,
  `a₁⊗a₂ ↦ a₁a₂` in degree 0 and `0` otherwise. `Cone(τ) ≃ Ã`, which is
  acyclic, so **`τ` is a quasi-isomorphism** and `Ā` is a canonical
  semi-free resolution of the diagonal bimodule.
- **Algebra structure on `Ã`** (Def 2.26–2.28, Lemma 2.27, Cor 2.29):
  `Ã = T_σ(H)` is a twisted tensor algebra for `H = A ⊗ₖ A`,
  `σ = (2.1)`; multiplication (2.82)
  `(a₁⊗…⊗a_p) ⊗_A (a_{p+1}⊗…⊗a_{p+q}) ↦
  (−1)^{(q−1)Σ₁ᵖ deg aᵢ} a₁⊗…⊗a_p a_{p+1}⊗…⊗a_{p+q}` with unit
  `e: A ↪ Ã`.
- **The map `μ`** (Def 2.30, (2.86)–(2.87)): degree-`−1` map
  `μ: Ā ⊗_A Ā → Ā`,
  `(a₁⊗…⊗a_p) ⊗_A (a_{p+1}⊗…⊗a_{p+q}) ↦
  (−1)^p a₁⊗…⊗a_p a_{p+1}⊗…⊗a_{p+q}` on twisted-complex level, plus an
  extra sign twist `q·Σ₁ᵖ deg aᵢ` as a map in `A-Mod-A`.
- **Lemma 2.31.** (1) `dμ = τ ⊗ Id − Id ⊗ τ`; (2) `τ ∘ μ = 0`.
- **Coalgebra structure** (Def 2.32, (2.88)–(2.89); Prop 2.33):
  comultiplication `Δ: Ā → Ā ⊗_A Ā`,
  `a₁⊗…⊗aₙ ↦ Σ_{p=1}^{n−1} (a₁⊗…⊗a_p⊗1) ⊗_A (1⊗a_{p+1}⊗…⊗a_n)`,
  plus extra sign `(−1)^{(n−i+1)Σ_{k<i} deg a_k}` as a map in `A-Mod-A`.
  **`(Ā, Δ, τ)` is a (counital) coalgebra in `(A-Mod-A, ⊗_A, A)`.**
  Note `τ ⊗ Id` and `Id ⊗ τ` are left inverses of `Δ`.

## 2. "Bar modules": terminology warning

> **F2.** [AL21] **never defines a "bar module"** as a standalone object.
> The objects of the bar category are ordinary DG modules (§3 below);
> "bar" always refers to resolving Hom-complexes through `Ā`
> (`E ⊗_A Ā`, `Hom_A(E ⊗_A Ā, F)`). Any Lean `BarModule` structure would
> be a project coinage, not a paper definition — flag it as such if
> introduced. The closest paper notions are:
> (a) the **bar resolution** `E ⊗_A Ā → E` (a semi-free resolution when
> `E` is h-projective; cf. Cor 3.6 proof);
> (b) the **A-infinity-module side** (§2.6, §3.1): `(Nod∞A)_dg`, the full
> subcategory of `Nod∞A` on DG modules, identified with `Modbar-A` by
> Prop 3.5.

## 3. The bar category ([AL21] §3.2)

**Definition 3.2.** For a DG category `A`, the bar category
`Modbar-A` is:

- Objects: same as `Mod-A` (DG `A`-modules).
- Homs (3.2): `Hom_{Modbar-A}(E,F) = Hom_A(E ⊗_A Ā, F)`,
  written `Hōmbar_A(E,F)`.
- Identity (3.3): `Id_E` is
  `E ⊗_A Ā →^{Id⊗τ} E ⊗_A A ≃ E`, where `τ: Ā → A` is the counit of
  the coalgebra `Ā` (cf. §2.1 for the "counit" language).
- Composition (3.4)–(3.5): for `α: E ⊗_A Ā → F`,
  `β: F ⊗_A Ā → G`,
  `β ∘ α = β ∘ (α ⊗ Id) ∘ (Id ⊗ Δ)`.
  Well-defined by coassociativity of `Δ` and the counit law
  `(τ ⊗ τ) ∘ Δ = τ` (used in Prop 3.3).

Bimodule version (3.6): for `M, N ∈ A-Mod-B`,
`Hōmbar_{A-B}(M,N) = Hom_{A-B}(Ā ⊗_A M ⊗_B B̄, N)`,
`Id_M = τ ⊗ Id ⊗ τ`, composition via `Δ ⊗ Id ⊗ Δ`.

**Inclusion `Υ`** (Prop 3.3, (3.7)):
`Υ: Mod-A ↪ Modbar-A` is the identity on objects and sends
`α: E → F` to `E ⊗_A Ā →^{α⊗τ} F ⊗_A A ≃ F`. Non-full; injective on
homs (precomposition with the surjection (3.3)); functorial by
`(τ ⊗ τ) ∘ Δ = τ`.

## 4. Comparison functor ([AL21] §§3.1–3.2, 3.6)

Two levels — a DG-isomorphism and its `H⁰`/derived shadow:

- **A-infinity picture** (§3.1, Prop 3.1): `(Nod∞A)_dg` (DG modules with
  A-infinity morphisms) contains `SF(A)` (semi-free) and sits inside
  `(Nod∞A)_hu`; the inclusions are quasi-equivalences, so
  `D(A) ≃ H⁰((Nod∞A)_dg) ≃ D∞(A)`. Tensor/Hom restrict
  (§3.1, end). Background: A-infinity-(bi)modules and their
  tensor products (§§2.6–2.9), semi-free resolution
  `(−)⊗∞_A A → Id` (Def 2.20, (2.69); Prop 2.21: quasi-iso iff the bar
  construction `B∞E` is acyclic; Cor 2.22: functorial semi-free
  resolution for H-unital modules).
- **`Ψ` (DG-isomorphism)** (Def 3.4, (3.8)–(3.12); Prop 3.5):
  `Ψ: Modbar-A → (Nod∞A)_dg`, identity on objects; on homs,
  `Hōmbar_A(E,F) = Hom_A(E ⊗_A Ā, F)` is identified with twisted-complex
  maps out of `… → E⊗A^⊗3 → E⊗A^⊗2 → E⊗A (deg 0)` (differentials
  `Σ(−1)^i Id^⊗i ⊗ m₂ ⊗ Id^⊗(n−i)`), hence with
  `Hom∞_A(E,F)` (families `E ⊗ A^⊗n → F`). `Ψ` identifies
  `Υ` with the strict-morphism inclusion. **Fidelity note:** checking
  that `Ψ` commutes with differentials is "a straightforward
  verification" comparing [AL17, §3.1]/[BK90, §1] twisted-complex signs
  with [LH03, §5.2] A-infinity-module signs — Lean will need both sign
  conventions pinned (see §9).
- **`Θ` (enhancement equivalence)** (Cor 3.6, (3.13)–(3.14)):
  `Θ: D(A) →∼ H⁰(Modbar-A)`. Proof: acyclics die in
  `H⁰((Nod∞A)_dg)`; `Υ` is precomposition with the quasi-iso
  `E ⊗_A Ā → E` (3.3); on h-projectives this is fully faithful, and every
  `E` is isomorphic to h-projective `E ⊗_A Ā`. So **`Modbar-A`
  DG-enhances `D(A)`**.
- **Morphism dictionary** (Lemma 3.7, (3.15)): `Θ` sends
  `α: E ⊗_A Ā → F` to `E →^{Id⊗τ⁻¹} E ⊗_A Ā →^{α′} F` in `D(A)`
  (`τ⁻¹` formal inverse). Uses that
  `Ā ⊗_A Ā →^{τ⊗Id − Id⊗τ} Ā` is null-homotopic, with contracting
  homotopy from Lemma 2.31.
- **Homotopy-equivalence criterion** (Cor 3.8): `E → F` in `Modbar-A`
  is a homotopy equivalence **iff** `E ⊗_A Ā → F` is a
  quasi-isomorphism in `Mod-A`. (Key bridge lemma for formalization:
  reduces bar-homotopy-invertibility to an ordinary quasi-iso.)
- **Convolution functor** (Def 3.40, (3.90)–(3.91); Prop 3.41;
  Cor 3.42): `T̄: Pre-Tr(Modbar-A) → Modbar-A` as
  `Pre-Tr(Modbar-A) →^{(−)~} Pre-Tr(Mod-A) →^T Mod-A →^Υ Modbar-A`,
  where `Ẽ = E ⊗_A Ā` and `α̃ = (α̂ ⊗ Id) ∘ (Id ⊗ Δ)` (Def 3.38,
  Lemma 3.39, (3.87)–(3.89)). `T̄` is a **quasi-equivalence and a
  homotopy inverse to the inclusion** `Modbar-A ↪ Pre-Tr(Modbar-A)`.
  Tensor/Hom/convolution of twisted complexes intertwine up to homotopy
  equivalence with explicit twisted differentials (Lemma 3.43,
  (3.92)–(3.94)) and dualisation signs (Lemma 3.44, (3.98)–(3.99);
  twist `(−1)^{j²+ij+1}`).

## 5. Tensor and Hom bifunctors ([AL21] §§3.2–3.3, Props 3.12–3.14)

- **`⊗̄`** (Def 3.9, (3.16)):
  `M ⊗̄_B N = M ⊗_B B̄ ⊗_B N`; on maps via `Δ²` (Sweedler notation
  `b_{(1)}⊗b_{(2)}⊗b_{(3)}`) with Koszul sign
  `(−1)^{deg β · deg(a⊗m⊗b_{(1)}⊗b_{(2)})}`.
- **`Hōmbar`** (Def 3.10, (3.17)–(3.19)): e.g.
  `Hōmbar_B(M,N) = Hom_B(M ⊗_B B̄, N)` with the action (3.18) built from
  the right adjoints `β_B`, `α_C` and the composition (3.4).
- **Composition maps** (Def 3.11, (3.20)–(3.22)) via `cmps`.
- **Prop 3.12**: `Θ` identifies `(−)⊗̄_A M`, `Hōmbar_B(M,−)` with derived
  `(−)⊗^L_A M`, `RHom_B(M,−)` (uses that `Ā ⊗_A M` is an h-projective
  resolution). **Prop 3.13**: `Ψ` identifies `⊗̄`/`Hōmbar` with the
  A-infinity `⊗∞`/`Hom∞`.
- **Tensor–Hom adjunction** (Prop 3.14, (3.23)–(3.30)): genuinely adjoint
  pairs `((−)⊗̄_A M, Hōmbar_B(M,−))` and `(M⊗̄_B(−), Hōmbar_A(M,−))`
  with explicit units `mlt` and counits `ev`, plus fully expanded
  element-level formulas (end of §3.3 proof block).

## 6. Acyclicity / resolution lemma ([AL21] §§2.10, 3.3–3.4)

This is the bar analogue of the bar resolution: the maps that *would*
be the unit isomorphisms are only homotopy equivalences, with
`M`-independent higher homotopies coming from endomorphisms of `Ā`.

- **The maps** ((3.33)–(3.34)): `A ⊗̄_A M →^α M` and
  `M →^γ Hōmbar_A(A,M)`, the bar analogues of the DG isomorphisms
  `A ⊗_A M ≃ M` (2.8) and `M ≃ Hom_A(A,M)` (2.10). They induce the same
  derived isomorphisms but are **homotopy equivalences, not
  isomorphisms** — "the biggest drawback of bar categories".
- **One-sided inverses** (Def 3.15, (3.37)–(3.38)): `M →^{β₀} A⊗̄M`
  right-inverse to `α`; `Hōmbar_A(A,M) →^{δ₀} M` left-inverse to `γ`
  (via `Id ⊗ τ`). Lemma 3.16: counits factor through `γ`
  ((3.39)); Lemma 3.17: action maps factor through `mlt`+`α`
  ((3.40)–(3.41)).
- **Bar-endomorphisms** (Def 3.18, (3.43); Prop 3.19): insertion-of-`k`-1s
  maps `λ_k: Ā → Ā` of degree `−k`; identities
  `Δ∘μ = (Id⊗μ)(Δ⊗Id) + (μ⊗Id)(Id⊗Δ)`; `μ∘Δ = λ₁`;
  recursive `λ_k = μ∘(Id⊗λ_{k−1})∘Δ = (−1)^{k+1}μ∘(λ_{k−1}⊗Id)∘Δ`;
  **`dλ_k = λ_{k−1}` for even `k`, `0` for odd `k`**.
- **Resolution data** (Def 3.20, (3.46)–(3.48); Prop 3.21):
  `β_k` (deg `−k`, via `λ_k⊗Id⊗τ`), `θ` (deg `−1`, via `μ⊗Id⊗τ`),
  `α` (deg 0, via `τ⊗τ⊗Id⊗τ`; `β₀` is (3.37)):
  (1) `dθ = Id − β₀∘α`; (2) `α∘β₀ = Id` **strictly**;
  (3) `β_k = θ^k ∘ β₀`; (4) `α∘β_k = 0` (`k ≥ 1`);
  (5) `dβ_k = β_{k−1}` (even `k`), `0` (odd `k`).
- **Freeness** (Prop 3.22, (3.49)): the sub-DG-category on
  `{α, β₀, θ}` is **free** on those generators modulo
  `dα = dβ₀ = 0`, `dθ = Id − β₀∘α`, `α∘β₀ = Id`, `α∘θ = 0`
  (a specialization of the universal homotopy-equivalence system
  (3.36) with `θ_x = 0`, `α∘θ_y = 0`, `φ = −θ_y²∘β`).
- **Dual side** (Def 3.23, (3.50)–(3.52); Props 3.24–3.25, (3.53)):
  `δ_k`, `κ` (deg `−1`), `γ` with `dκ = γ∘δ₀ − Id`,
  `δ₀∘γ = Id` strictly, `δ_k = δ₀∘κ^k`, `δ_k∘γ = 0`, same parity rule.
- **Right-action versions** ((3.54)–(3.59)): same statements with extra
  signs `(−1)^{k(k+1)/2}` on `β_k`/`δ_k` and **`−μ`** (resp. `−cmps`)
  in `θ`/`κ`. **Fidelity note:** these right-side signs are easy to
  drop; they must be reproduced exactly.
- **Left vs right `β`** (Def 3.26, (3.61); Lemma 3.27):
  `β^l_B, β^r_B: B → B⊗̄B` differ by a boundary:
  `dπ_B = β^r_B − β^l_B` with `π_B` induced by `μ`.
- **Functoriality** (Prop 3.28, (3.62)–(3.70)): `β` is strictly natural
  ((3.67) commutes); `α` is only **homotopy natural** with explicit
  commutators (3.65)–(3.66); `θ`-squares have commutators (3.69)–(3.70)
  (via Prop 3.19(1)). Cor 3.30 + Def 3.29: for **fiberwise**
  `Mod-A^opp`/`Mod-B` maps the `α`/`θ` squares commute strictly
  (uses `τ ∘ μ = 0`).
- **A-infinity-side resolution** (§2.10): Prop 2.21 + Cor 2.22 —
  `(−)⊗∞_A A → Id` is a functorial semi-free (hence strictly unital/DG
  when applicable) resolution on H-unital modules; quasi-iso iff `B∞E`
  acyclic. (Generalizes [LH03] Ch. 4.)

## 7. Dualisation and homotopy adjunction ([AL21] §§3.5, 4.1–4.4)

- **Duals** (Def 3.31): `(−)^Ā = Hōmbar_A(−,A)`,
  `(−)^B̄ = Hōmbar_B(−,B)`; adjunction (3.72), units/counits
  (3.73)–(3.74). Lemma 3.32: unit/counit are homotopy equivalences on
  `A`-/`B`-perfect bimodules; duals restrict to quasi-equivalences
  (3.75)–(3.76). Lemma 3.34: the comparison map (3.79) is a homotopy
  equivalence when `N` is `B`-perfect or `L` is `A`-perfect (instance of
  (2.14)). Lemma 3.36: `M` is `B`-perfect iff
  `(−)⊗̄M^B̄ →^{η_B} Hōmbar_B(M,−)` is a homotopy equivalence of functors
  (and `A`-dually) — the recognition principle behind Thm 4.1.
- **Tensor functors** (Prop 4.1): `f` has a right adjoint ⟺ `f`
  continuous ⟺ `f ≃ H⁰((−)⊗̄M)`. **Theorem 4.1 (homotopy-adjunction
  TFAE)**: for `f ≃ (−)⊗^L M`, right adjoint continuous ⟺ `f` preserves
  compacts ⟺ `M` is `B`-perfect ⟺ `(−)⊗̄M^B̄` is the right adjoint; and
  `A`-dually for the left adjoint with `M^Ā`.
- **Traces/actions** (Def 4.2, (4.1); Def 4.4, (4.7)–(4.10)): homotopy
  counits `tr: M⊗̄M^Ā → A`, `M^B̄⊗̄M → B` (Tensor-Hom counits at the
  diagonal); homotopy units `act: A → M⊗̄M^B̄` (resp. `B → M^Ā⊗̄M`) as
  `act` followed by fixed homotopy inverses `ζ` of `η` (Def 4.3,
  (4.2)–(4.6), with fixed higher homotopies `ω, ω′, φ` as in (3.36)).
- **Triangle identities up to homotopy** (Def 4.5, (4.11)–(4.16);
  Prop 4.6, (4.20)–(4.23); Cor 4.7, (4.24)–(4.25)): e.g.
  `F →^{Fact} FRF →^{trF} F = Id + dχ_B`, with explicit degree-`−1`
  homotopies `χ`, `χ′`, `ξ′`. F/L-dually. Special conventions for
  `R tr R`, `tr L`, and iterated traces are in force throughout §4.2
  (evaluate `Rtr`/`trL` first; left-contraction default) — **any
  formalization must adopt these conventions verbatim or restate every
  map**.
- **Canonical twisted complexes** (Thm 4.2, (4.38)–(4.41); Thm 4.3):
  e.g. `FR → FRFR → FR → Id_B` (differentials
  `FactR`, `ξ′_B`, `FRtr − trFR`, `tr`) and
  `Id_A → RF → RFRF → RF` (differentials `act`, `−υ_B`, `ν_B`,
  `actRF − RFact`, `ξ_B`, `RtrF`) are twisted complexes whose
  convolutions are `T²` / `C²`, the squares of the spherical twist /
  cotwist. §4.4 / Thm 4.4: four Postnikov systems computing the (4.38)
  convolution, with intrinsic derived-category description.

## 8. Derived module–comodule equivalence ([AAL] §§7–8)

Statements only; proofs and the full unitality package are in
`docs/aal-definitions.md` §§8–9, 12–13.

- **Homotopy-adjoint algebra–coalgebra** ([AAL] Def 7.1.1): `C ⊣ A`
  with unit/counit `(η₁, ε₁)` plus higher `ηᵢ: Id → CⁱA`,
  `εᵢ: AⁱC → Id` of degree `1−i` making `Id ⊕ A` a `C`-comodule–`A`-module
  (differentials (7.1) with `r_{k+1} = Σ C^k m_{n+1} ∘ … ∘ η_{k₁}A`)
  and dually `C` an `A`-module–`C`-comodule. Strict case: compatibility
  (7.2)–(7.3); `η₂`/`ε₂` are the homotopies for (7.2)/(7.3) (7.4).
- **Adjunction (co)monads** ([AAL] Prop 7.2 / Thm 8.4): for a homotopy
  adjoint triple `(L,F,R)`, `RF` (resp. `LF`) is a strict algebra
  (resp. coalgebra), strongly homotopy (co)unital, and they are
  homotopy adjoint with explicit `ηᵢ, εᵢ`. Enhanced version: any
  enhanced exact functor's adjunction monad/comonad enhance to strictly
  (co)associative, bimodule-homotopy-(co)unital structures.
- **Module–comodule correspondence** ([AAL] Thm 7.1/7.2.1): for
  strongly homotopy unital `A`, bicomodule homotopy counital `C`, `C ⊣ A`
  homotopy adjoint: **`Dc(C) ≃ Dc(A)`** via
  `Dc(A) ≃ Dc(Kleisli_S(A))`, `Dc(C) ≃ Dc(cokleisli_S(C))` and the
  A-infinity-quasi-equivalence `E_•: cokleisli_S(C) → kleisli_S(A)`
  (`E = Id` on objects),
  `Eₙ(αₙ⊗…⊗α₁) = αₙA ∘ … ∘ (α₁C^{n−1}A) ∘ F₁ηₙ` (7.5),
  a quasi-equivalence since `E₁ = (−)A ∘ η₁` is one.
- **Application** ([AAL] Thm 8.5): for an adjoint triple `(L,F,R)` of
  enhanced exact functors, **`Dc(RF) ≃ Dc(LF)`** — the DG Barr–Beck
  input.

## 9. Sign conventions (read before formalizing)

1. Twisted complexes: `(-1)^j dα_ij + Σ_k α_kj ∘ α_ik = 0` (Def 2.1);
   morphism differential `dγ = (−1)^l d_Aγ + Σ(β∘γ − (−1)^p γ∘α)`
   (Def 2.2). Matches AAL (2.1).
2. Bar differentials: twisted-complex level `Σ(−1)^i` (2.72); explicit
   internal part carries `(−1)^{n+Σ_{j<i}deg a_j}` (2.73).
3. `μ`: `(−1)^p` on the nose (2.87) + extra `q·Σ₁ᵖdeg` in `A-Mod-A`;
   `Δ`: deconcatenation (2.89) + extra `(−1)^{(n−i+1)Σ_{k<i}deg a_k}`.
4. `λ_k`: signed 1-insertions (3.43); parity rule `dλ_k = λ_{k−1}`
   (even) / `0` (odd) (Prop 3.19(6)).
5. Right-action mirrors carry `(−1)^{k(k+1)/2}` and `−μ`/`−cmps`
   ((3.54)–(3.59)).
6. Convolution of twisted complexes: signs in (3.92)–(3.94)
   (`(−1)^{l(k−m+1)}`, `(−1)^k`, `(−1)^{m(m−k)+l+1}`,
   `(−1)^{(l−n+1)k}`); dualisation twist `(−1)^{j²+ij+1}` (3.98)–(3.99).
7. A-infinity signs are **Lefèvre's** ([LH03], via [Kel94, §6.6] and
   [AL17]): must be reconciled with Tau Ceti's Getzler–Jones/Keller
   `Stasheffₙ` (`(−1)^{r+s·t}`) before any Lean bridge — see
   `docs/aal-definitions.md` §3, fidelity warning.

## 10. Open fidelity questions for Lean

- **Q1.** Confirm the pinned arXiv version of [AL21] (v4 = journal text
  used here) and of [AAL]; re-verify every number in §§7–8 against it
  (cf. F1).
- **Q2.** If a `BarModule` type is introduced, record explicitly that it
  is a project coinage (cf. F2); the paper-faithful carrier is
  `E ⊗_A Ā` with Hom-complexes `Hom_A(E ⊗_A Ā, F)`.
- **Q3.** Ground field hypothesis: track `k` a field wherever Cor 3.6 /
  Prop 3.1 / Thm 4.1 are used; the basic DG category exists over a
  commutative ring but the enhancement theorems do not.
- **Q4.** `α∘β₀ = Id` is strict but `β₀∘α ≃ Id` only up to `θ`
  (Prop 3.21); the handedness flips on the dual side
  (`δ₀∘γ = Id`, `dκ = γ∘δ₀ − Id`). Do not symmetrize.
- **Q5.** `α` is only homotopy natural (Prop 3.28(2)); strict
  naturality of `β` vs homotopy naturality of `α` must be kept distinct
  in any functoriality lemma. Fiberwise-strict case (Cor 3.30) needs
  `τ ∘ μ = 0`.
- **Q6.** §4.2's suppression conventions (β-insertion, left-contraction,
  evaluate `Rtr`/`trL` first) are load-bearing for Thms 4.2–4.4; a Lean
  statement of those theorems must fix the same conventions.
- **Q7.** The `ζ/ω/φ` data (Def 4.3) are **fixed choices** (existence is
  non-canonical, (3.36)); formalized statements depending on them must
  thread the choice or quantify over all choices.
