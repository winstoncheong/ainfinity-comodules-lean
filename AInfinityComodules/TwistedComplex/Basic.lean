module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic

public import Mathlib.Algebra.Ring.Defs

public section

/-!
# Finite twisted complexes of complexes over a ring

A **finite twisted complex** of complexes over a commutative ring `R` is the
concrete data underlying a one-sided twisted complex in the sense of Bondal
and Kapranov: finitely many complexes `C i`, `i : Fin n`, together with
degree-one maps `δ i j : C i ⟶ C j` that are strictly lower-triangular
(`δ i j = 0` whenever `i ≤ j`) and satisfy the Maurer–Cartan equation

  `d (δ i j x) + (δ i j (d x) + ∑ k, δ k j (δ i k x)) = 0`

componentwise. The **total complex** has `D = d + δ` as differential, and the
Maurer–Cartan equation is exactly what makes `D ^ 2 = 0`.

## Sign conventions

For a degree-one map `φ` between complexes, the Hom-complex differential is
`dHom φ = d ∘ φ + φ ∘ d` (since `dφ = d ∘ φ - (-1)^|φ| φ ∘ d` with `|φ| = 1`).
Hence the Maurer–Cartan equation `mc` below is the Keller-order equation
`d δ + δ ∘ δ = 0`. This matches Tau Ceti's `TauCeti.DGTwistedObject`, whose
Maurer–Cartan equation `d δ = dgComp δ δ` is the Keller-order equation
`d δ + δ ∘ δ = 0`
(`TauCeti.DGTwistedObject.dgDifferential_twist_add_negOnePow_smul_dgComp_eq_zero`),
and whose one-sidedness condition
(`TauCeti.DGTwistedObject.IsOneSided`) asks that the twisting entry from
`Xᵢ` to `Xⱼ` vanish whenever `level i ≤ level j` — here `level` is the index
itself. The bridge to `DGTwistedObject` (roadmap item T3) will transport
`totalDiff_sq` along these matching conventions.

## References

* A. I. Bondal and M. M. Kapranov, *Enhanced triangulated categories*,
  Section 1 (one-sided twisted complexes).
* R. Anno, S. Arkhipov, T. Logvinenko,
  *A-infinity (co)algebras and (co)modules in monoidal DG categories*
  (arXiv:2303.11826): the programmatic context (bar / comodule layer).
-/

open Finset

universe u

variable (R : Type u) [CommRing R]

/-- Data of a finite twisted complex of complexes over `R`: complexes
`C i` (stored as graded modules with square-zero differentials `d`),
together with strictly lower-triangular degree-one maps `δ i j`
satisfying the Maurer–Cartan equation `mc`. -/
structure TwistedComplexData (R : Type u) [CommRing R] (n : ℕ) where
  mod : Fin n → ℤ → Type u
  addCommGroup : ∀ i p, AddCommGroup (mod i p)
  module : ∀ i p, Module R (mod i p)
  d : ∀ i p, mod i p →ₗ[R] mod i (p + 1)
  d_sq : ∀ i p x, d i (p + 1) (d i p x) = 0
  δ : ∀ i j p, mod i p →ₗ[R] mod j (p + 1)
  tri : ∀ i j : Fin n, i ≤ j → ∀ p, δ i j p = 0
  mc : ∀ i j p (x : mod i p),
    d j (p + 1) (δ i j p x)
      + (δ i j (p + 1) (d i p x) + ∑ k, δ k j (p + 1) (δ i k p x)) = 0

namespace TwistedComplexData

variable {n : ℕ} (T : TwistedComplexData R n)

instance instAdd (i : Fin n) (p : ℤ) : AddCommGroup (T.mod i p) :=
  T.addCommGroup i p

instance instMod (i : Fin n) (p : ℤ) : Module R (T.mod i p) :=
  T.module i p

/-- The degree-`p` piece of the total complex: the direct sum of the
degree-`p` pieces of the constituents (a finite product). -/
abbrev Total (p : ℤ) : Type u :=
  ∀ i : Fin n, T.mod i p

/-- The total differential `D = d + δ`:
`(D f) j = d (f j) + ∑ i, δ i j (f i)`. -/
@[expose]
noncomputable def totalDiff (p : ℤ) : Total R T p →ₗ[R] Total R T (p + 1) where
  toFun f j := T.d j p (f j) + ∑ i, T.δ i j p (f i)
  map_add' f g := by
    funext j
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
    ac_rfl
  map_smul' r f := by
    funext j
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum, smul_add]

theorem totalDiff_apply (p : ℤ) (f : Total R T p) (j : Fin n) :
    totalDiff R T p f j = T.d j p (f j) + ∑ i, T.δ i j p (f i) :=
  rfl

/-- The total differential squares to zero. Expanding `D (D f)` at `j`,
the `d ∘ d` term vanishes by `d_sq`, and the remaining terms regroup —
one summand per `i : Fin n` — into instances of the Maurer–Cartan
equation `mc`. -/
theorem totalDiff_sq (p : ℤ) (f : Total R T p) :
    totalDiff R T (p + 1) (totalDiff R T p f) = 0 := by
  funext j
  have expand_d : T.d j (p + 1) (totalDiff R T p f j)
      = ∑ i, T.d j (p + 1) (T.δ i j p (f i)) := by
    rw [totalDiff_apply, map_add, map_sum, T.d_sq j p (f j), zero_add]
  have expand : ∀ l : Fin n, T.δ l j (p + 1) (totalDiff R T p f l)
      = T.δ l j (p + 1) (T.d l p (f l))
        + ∑ i, T.δ l j (p + 1) (T.δ i l p (f i)) := by
    intro l
    rw [totalDiff_apply, map_add, map_sum]
  have swap : (∑ l : Fin n, ∑ i : Fin n, T.δ l j (p + 1) (T.δ i l p (f i)))
      = ∑ i : Fin n, ∑ k : Fin n, T.δ k j (p + 1) (T.δ i k p (f i)) :=
    Finset.sum_comm
  simp only [Pi.zero_apply]
  rw [totalDiff_apply, expand_d]
  simp only [expand, Finset.sum_add_distrib]
  rw [swap]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact T.mc i j p (f i)

/-- The total complex as a Mathlib cochain complex, with differential
`D = d + δ`. -/
noncomputable def totalComplex : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.of (fun p => ModuleCat.of R (Total R T p))
    (fun p => ModuleCat.ofHom (totalDiff R T p)) (fun p => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom,
        ModuleCat.hom_zero, LinearMap.zero_apply]
      exact totalDiff_sq R T p x)

-- The square-zero law for the total differential, with the axioms it
-- depends on (standard axioms only — no `sorryAx`).
#print axioms TwistedComplexData.totalDiff_sq

end TwistedComplexData
