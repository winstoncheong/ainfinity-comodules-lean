module

public import TauCeti.Algebra.Coalgebra.Comodule.GradedCoderivation
public import TauCeti.Algebra.Homology.AInfinity.Algebra.CoaugmentedBar
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Grading

/-!
# Coaugmented differential graded coalgebras

A coaugmented differential graded (DG) coalgebra is a graded coalgebra equipped with a
degree-one square-zero differential compatible with comultiplication.  This file packages
that primary strict definition, together with the bar DG coalgebra of an `A∞` algebra as
the key example.

The compatibility is the signed co-Leibniz law for comultiplication: the differential
is a graded coderivation of the coalgebra over itself (via the regular comodule
`Comodule.instSelf`), with the Koszul sign obtained when the differential crosses the
left comultiplication factor.  It is stated directly with `Coalgebra.comul` — the
unfolding of `Comodule.IsGradedCoderivationOver` at the regular comodule — so that all
proofs go through proved equations.  The counit compatibility `ε ∘ d = 0` is the exact
dual of `d 1 = 0` for DG algebras
(`TauCeti.IsDGAlgebra.map_one_eq_zero`); on the bar construction it says the differential
annihilates the coaugmentation (the empty word).

This mirrors the conventions of
`TauCeti/Algebra/Homology/AInfinity/Module/Right/Basic.lean`: the structure is stored in
suspended-bar form (grading + differential + compatibility + square-zero), suspension is
modelled by shifting the internal grading (`InternalGrading.shift 1`, so no new carrier
type is introduced), and signs follow Getzler–Jones (*A-infinity algebras and the cyclic
bar complex*, Sections 1–2) and Keller (*Introduction to A-infinity algebras and modules*).

## Main definitions

* `TauCeti.DGCoalgebra`: a coaugmented DG coalgebra (grading + degree-one square-zero
  coderivation + counit compatibility).
* `TauCeti.barDGCoalgebra`: the bar DG coalgebra of an `A∞` algebra, on the coaugmented
  tensor coalgebra with the extended bar differential.

## References to arXiv:2303.11826

* The strict DG case of an `A∞`-coalgebra (AAL **Def. 6.1.2**, §10): a coalgebra is an
  `A∞`-coalgebra when its cobar-construction (6.1) is a twisted complex; for a DG
  coalgebra the higher cooperations vanish and the condition collapses to
  `d² = 0` plus the coderivation law below.  See also the Positselski comparison for DG
  coalgebras over `mod k` (AAL §6.6 / §12).
* The counit compatibility is the counitality dictionary of AAL §6.4 (§12): dual to the
  unit axiom `dη = 0` of DG algebras.
* ⚠️ **Sign fidelity warning** (see `docs/aal-definitions.md`, §3): AAL's
  Stasheff/cobar signs are Lefèvre's, `(-1)^{jk+l}`, while Tau Ceti — and hence this
  file — pins the Getzler–Jones/Keller sign `(-1)^{r+st}`.  The two conventions agree on
  which *unsuspended* structures they describe only up to the documented suspension-sign
  translation; the explicit reconciliation lemma is deferred to the Stasheff-style
  comodule chunk (roadmap C4).  Nothing here is silently mixed.

## Design notes

* The differential is required to satisfy the signed co-Leibniz law with
  comultiplication.  This is `Comodule.IsGradedCoderivationOver` unfolded at the regular
  comodule, stated directly so that downstream proofs use equation lemmas
  (`TensorWords.comul_eq_deconcatenation`, `TensorWords.koszulTwist_grading`) rather than
  unfolding definitions across module boundaries.  The whole comodule-coderivation API
  still applies morally: the bar instance is proved from
  `AInfinityAlgebra.isGradedCoderivation_coaugmentedBarDifferential`.
* Coaugmentation is recorded through the counit (`ε ∘ d = 0`), not through a chosen
  section `R → C`, since Mathlib coalgebras carry no distinguished coaugmentation.
  The bar instance additionally kills the empty word (`barDGCoalgebra_one`).
-/

public section

open scoped TensorProduct

namespace TauCeti

universe uR uC uA

variable {R : Type uR} {C : Type uC}
  [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- A coaugmented differential graded coalgebra: an internally `ℤ`-graded `R`-coalgebra `C`
together with a degree-one square-zero differential which is a graded coderivation of the
coalgebra over itself.

The grading is stored *internally*; suspension is modelled by shifting it, so no new
carrier type is introduced.  The co-Leibniz law reads, with `Δ` comultiplication and `τ`
the degree-`1` Koszul twist,

`Δ ∘ d = (d ⊗ 1) ∘ Δ + ((1 ⊗ d) ∘ τ) ∘ Δ`,

the dual of the graded Leibniz rule of `TauCeti.IsNonUnitalDGAlgebra`.  The counit field
`ε ∘ d = 0` is the dual of `d 1 = 0` and records compatibility with the coaugmentation.

This is the strict (DG) case of an `A∞`-coalgebra in the sense of AAL Def. 6.1.2 (§10):
the twisted-complex condition on the cobar-construction (6.1) collapses to `d² = 0`
once the higher cooperations vanish. -/
structure DGCoalgebra (R : Type uR) (C : Type uC)
    [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C] where
  /-- The internal cohomological grading of the coalgebra. -/
  grading : InternalGrading R C
  /-- The DG coalgebra differential. -/
  differential : C →ₗ[R] C
  /-- The differential has degree one for the internal grading. -/
  isHomogeneous_differential :
    LinearMap.IsHomogeneous differential grading.piece grading.piece 1
  /-- The signed co-Leibniz law: comultiplying after differentiating equals differentiating
  each factor after comultiplying, with the Koszul twist (of degree one, the degree of the
  differential) on the right factor coming from the differential crossing the left factor.
  This is `Comodule.IsGradedCoderivationOver` unfolded at the regular comodule
  (`Comodule.instSelf`, whose coaction is comultiplication). -/
  isCoderivation_differential :
    Coalgebra.comul (R := R) (A := C) ∘ₗ differential =
      differential.rTensor C ∘ₗ Coalgebra.comul (R := R) (A := C) +
        (differential.lTensor C ∘ₗ (grading.koszulTwist 1).rTensor C) ∘ₗ
          Coalgebra.comul (R := R) (A := C)
  /-- The differential squares to zero. -/
  differential_sq : differential ∘ₗ differential = 0
  /-- The differential lands in the augmentation ideal: the counit vanishes on it.  This is
  the coaugmentation compatibility, dual to `d 1 = 0` for DG algebras. -/
  counit_comp_differential : Coalgebra.counit (R := R) (A := C) ∘ₗ differential = 0

namespace DGCoalgebra

/-- The stored differential squares to zero. -/
@[simp]
theorem differential_sq_zero (𝒞 : DGCoalgebra R C) :
    𝒞.differential ∘ₗ 𝒞.differential = 0 :=
  𝒞.differential_sq

/-- The differential sends homogeneous elements up by one degree. -/
theorem differential_mem_piece (𝒞 : DGCoalgebra R C) {p : ℤ} {x : C}
    (hx : x ∈ 𝒞.grading.piece p) :
    𝒞.differential x ∈ 𝒞.grading.piece (p + 1) :=
  𝒞.isHomogeneous_differential.map_mem hx

/-- The signed co-Leibniz law with comultiplication, evaluated on one element.  Applying
the differential and then comultiplying equals comultiplying first and then differentiating
each factor, with the Koszul sign on the right factor coming from the differential crossing
the left factor. -/
theorem comul_differential (𝒞 : DGCoalgebra R C) (x : C) :
    Coalgebra.comul (R := R) (A := C) (𝒞.differential x) =
      𝒞.differential.rTensor C (Coalgebra.comul (R := R) (A := C) x) +
        𝒞.differential.lTensor C ((𝒞.grading.koszulTwist 1).rTensor C
          (Coalgebra.comul (R := R) (A := C) x)) :=
  LinearMap.congr_fun 𝒞.isCoderivation_differential x

/-- The signed co-Leibniz law in coaction language.  This is `comul_differential` with
comultiplication identified with the coaction of the regular comodule
(`Comodule.instSelf_coact`). -/
theorem differential_coact (𝒞 : DGCoalgebra R C) (x : C) :
    Comodule.coact (R := R) (C := C) (M := C) (𝒞.differential x) =
      𝒞.differential.rTensor C (Comodule.coact (R := R) (C := C) (M := C) x) +
        𝒞.differential.lTensor C ((𝒞.grading.koszulTwist 1).rTensor C
          (Comodule.coact (R := R) (C := C) (M := C) x)) := by
  rw [Comodule.instSelf_coact]
  exact 𝒞.comul_differential x

end DGCoalgebra

section Bar

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]

open TensorWords

/-- The extended bar differential satisfies the signed co-Leibniz law with
comultiplication.  This transports `AInfinityAlgebra.isGradedCoderivation_…` across the
identifications `comul = deconcatenation` (`TensorWords.comul_eq_deconcatenation`) and
`(grading G).koszulTwist = letterwise twist` (`TensorWords.koszulTwist_grading`), using
only proved equations. -/
theorem isCoderivation_coaugmentedBarDifferential (𝒜 : AInfinityAlgebra R A) :
    Coalgebra.comul (R := R) (A := TensorWords R A) ∘ₗ 𝒜.coaugmentedBarDifferential =
      𝒜.coaugmentedBarDifferential.rTensor (TensorWords R A) ∘ₗ
          Coalgebra.comul (R := R) (A := TensorWords R A) +
        (𝒜.coaugmentedBarDifferential.lTensor (TensorWords R A) ∘ₗ
          ((TensorWords.grading (𝒜.grading.shift 1)).koszulTwist 1).rTensor
            (TensorWords R A)) ∘ₗ
          Coalgebra.comul (R := R) (A := TensorWords R A) := by
  have h := TensorWords.isGradedCoderivation_iff.mp
    𝒜.isGradedCoderivation_coaugmentedBarDifferential
  rw [TensorWords.comul_eq_deconcatenation, TensorWords.koszulTwist_grading]
  exact h

/-- The counit of the tensor coalgebra vanishes on the extended bar differential.  This is
the coaugmentation compatibility of the bar DG coalgebra. -/
theorem counit_comp_coaugmentedBarDifferential (𝒜 : AInfinityAlgebra R A) :
    Coalgebra.counit (R := R) (A := TensorWords R A) ∘ₗ
      𝒜.coaugmentedBarDifferential = 0 := by
  simpa using TensorWords.IsGradedCoderivation.counit_comp
    𝒜.isGradedCoderivation_coaugmentedBarDifferential

/-- The bar DG coalgebra of an `A∞` algebra: the coaugmented tensor coalgebra `Tᶜ(sA)`
with the extended bar differential.  The carrier models suspension by shifting the
internal grading; the differential acts on `Tᶜ(A)` while the grading interprets that
carrier as `Tᶜ(sA)`.

This packages the bar differential of `AInfinityAlgebra` (itself the suspended-bar form
of the `A∞` structure, AAL §3.1) as a DG coalgebra in the sense of `DGCoalgebra` — the
strict case of AAL Def. 6.1.2 (§10). -/
noncomputable def barDGCoalgebra (𝒜 : AInfinityAlgebra R A) :
    DGCoalgebra R (TensorWords R A) where
  grading := TensorWords.grading (𝒜.grading.shift 1)
  differential := 𝒜.coaugmentedBarDifferential
  isHomogeneous_differential := by
    simpa only [TensorWords.grading_piece] using
      𝒜.isHomogeneous_coaugmentedBarDifferential
  isCoderivation_differential := isCoderivation_coaugmentedBarDifferential 𝒜
  differential_sq := 𝒜.coaugmentedBarDifferential_sq
  counit_comp_differential := counit_comp_coaugmentedBarDifferential 𝒜

/-- The grading of the bar DG coalgebra is the total-degree grading on tensor words. -/
@[simp]
theorem barDGCoalgebra_grading (𝒜 : AInfinityAlgebra R A) :
    (barDGCoalgebra 𝒜).grading = TensorWords.grading (𝒜.grading.shift 1) := by
  simp only [barDGCoalgebra]

/-- The differential of the bar DG coalgebra is the extended bar differential. -/
@[simp]
theorem barDGCoalgebra_differential (𝒜 : AInfinityAlgebra R A) :
    (barDGCoalgebra 𝒜).differential = 𝒜.coaugmentedBarDifferential := by
  simp only [barDGCoalgebra]

/-- The differential of the bar DG coalgebra squares to zero. -/
@[simp]
theorem barDGCoalgebra_sq (𝒜 : AInfinityAlgebra R A) :
    (barDGCoalgebra 𝒜).differential ∘ₗ (barDGCoalgebra 𝒜).differential = 0 :=
  (barDGCoalgebra 𝒜).differential_sq

/-- The differential of the bar DG coalgebra annihilates the empty word, i.e. it respects
the coaugmentation. -/
@[simp]
theorem barDGCoalgebra_one (𝒜 : AInfinityAlgebra R A) :
    (barDGCoalgebra 𝒜).differential 1 = 0 :=
  𝒜.coaugmentedBarDifferential_one

end Bar

end TauCeti
