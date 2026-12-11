# Survey: Tau Ceti's A-infinity API

Task A of the A-infinity comodules / twisted complexes project.
Method: every name below was verified by `grep`/`read` against the Tau Ceti
checkout at `~/workspace/tau-ceti` (commit `95f09254dec4`, Lean
`v4.36.0-rc2` per `lean-toolchain`). No name is guessed.

Scope: `TauCeti/Algebra/Homology/AInfinity/` (roots `Algebra.lean`,
`Coderivation.lean`, `Stasheff.lean`; subdirs `Algebra/`, `Module/Right/`,
`Bimodule/`), the backing tensor-coalgebra layer
`TauCeti/LinearAlgebra/TensorCoalgebra/`, and DG-category / twisted-complex /
comodule material anywhere else in the tree.

File inventory of the A-infinity tree (76 files): see §8.

## 1. Ground ring, grading, and global conventions

- **Ground ring.** Everything is over `[CommRing R]` with carriers
  `[AddCommGroup X] [Module R X]`. Multilinear maps need only `[Ring R]`
  in `Stasheff.lean`'s unsuspended section; the suspended comparison needs
  a commutative ring.
- **Grading.** Internal cohomological `ℤ`-grading via
  `TauCeti.InternalGrading R X` with pieces `grading.piece : ℤ → Submodule R X`.
  Homogeneity is `MultilinearMap.IsHomogeneous` / `LinearMap.IsHomogeneous`
  against piece families.
- **Suspension.** There is no separate suspended type. Suspension is modelled
  by shifting the grading: `grading.shift 1` interprets a carrier as `sX`.
  The shift is degree `-1` in the Getzler–Jones/Keller convention used
  throughout (see `Algebra.lean` module docstring).
- **Operation degrees.** `m n : MultilinearMap R (fun _ : Fin n ↦ A) A` has
  degree `2 - n` (`AInfinityAlgebra.m_degree`, requires `0 < n`).
  Uncurved nonunital: `m_zero : m 0 = 0` is stored.
- **Signs.** Koszul signs are carried by `InternalGrading.koszulTwist` and the
  scalar `negOnePowCast R (e : ℤ)`. The arity-two identity has sign
  `(-1)^|a|` on `m₂(a, m₁(b))` (`stasheff_arity_two`); arity three is
  ordinary associativity when `m₃ = 0` (`m_two_assoc_of_m_three_eq_zero`).
  The structural Stasheff coefficient is `(-1)^(r + s*t)` plus the Koszul
  factor of `m_s` (degree `2 - s`) crossing the length-`r` prefix
  (`stasheffTerm`). Suspension exponents live in
  `MultilinearMap.suspExp`, with the bridge identity
  `AInfinity.suspExp_replaceDeg`.
- **Dual presentation.** Every notion is stored in *suspended bar form*
  (Taylor map / square-zero coderivation) with the *unsuspended* operations
  (`m`, Stasheff sums) derived or equivalent. The equivalence
  `b ∘ b = 0 ↔ ∀ n, Stasheffₙ` is proved once per notion
  (e.g. `barDifferential_sq_iff_stasheff`,
  `IsSuspension.comp_self_eq_zero_iff_forall_stasheffSum_eq_zero`,
  `barDifferential_sq_iff_taylor_comp_eq_zero` for modules).

## 2. A-infinity algebras

Root files: `AInfinity/Algebra.lean`, `AInfinity/Stasheff.lean`,
`AInfinity/Coderivation.lean`.

- `TauCeti.AInfinityAlgebra (R) (A)` (`Algebra.lean:65`, structure) with fields
  `grading`, `m`, `m_zero`, `m_degree`, `taylor : ReducedTensorWords R A →ₗ[R] A`,
  `taylor_isSuspension : AInfinity.IsSuspension grading taylor m`,
  `bar_square_zero`. Extensionality in grading + `m` only (`AInfinityAlgebra.ext`).
- `TauCeti.AInfinityAlgebra.barDifferential` (`Algebra.lean:92`):
  `ReducedTensorWords.gradedCoderiv (grading.shift 1) taylor 1`;
  degree-one (`isHomogeneous_barDifferential`), graded coderivation
  (`isGradedCoderivation_barDifferential`), square-zero (`barDifferential_sq`).
- Constructors: `AInfinityAlgebra.ofStasheff` (from homogeneous ops +
  suspension Taylor map + all Stasheff identities),
  `AInfinityAlgebra.ofTaylor` (from a degree-one Taylor map with square-zero
  bar coderivation; ops are `AInfinity.desuspension`).
- Accessors: `differential` (= `m 1` as `A →ₗ[R] A`),
  `mul` (= `m 2` as `A →ₗ[R] A →ₗ[R] A`), `m_three_mem_piece`,
  vanishing/additivity simp lemmas for `m 2`/`m 3`.
- Stasheff theorems: `stasheff` (all arities, homogeneous inputs),
  `stasheff_arity_one`–`stasheff_arity_four` (verbatim),
  `m_one_m_two`, `m_one_m_three` (arbitrary inputs, Koszul twists),
  `differential_comp_self_eq_zero`, `m_one_koszulTwist`, `koszulTwist_m_two`,
  `taylor_of_two/three`, `barDifferential_of_two`, `barDifferential_ofLetter`.
- Suspension bridge (`Coderivation.lean`): `AInfinity.IsSuspension`,
  `AInfinity.suspensionTaylor` (+ `isSuspension_suspensionTaylor`),
  `AInfinity.desuspension` (+ `isSuspension_desuspension`,
  `IsSuspension.eq_desuspension`, `suspensionTaylor_desuspension`,
  `isHomogeneous_desuspension`), component identity
  `IsSuspension.taylorComponent_comp_self_apply` and the iff
  `IsSuspension.comp_self_eq_zero_iff_forall_stasheffSum_eq_zero`,
  plus arity 1–4 iff lemmas.
- Combinatorics (`Stasheff.lean`): `AInfinity.blockDeg`, `replaceDeg`,
  `stasheffTerm`, `stasheffSum`, `suspendedStasheffTerm`,
  `suspendedStasheffSum`, `suspendedStasheffSum_eq_smul`,
  `suspendedStasheffSum_eq_zero_iff`, `stasheffSum_one/two/three/four`,
  `sum_stasheff_reflect`, DG-degeneration lemmas.

### Bar constructions and algebra-side files (`Algebra/`)

- `Algebra/BarDifferential.lean`: `higherTaylor`, `higherBarDifferential`
  (collapses blocks of length ≥ 2; strictly filtration-lowering:
  `higherBarDifferential_filtration`), filtration lemmas
  `barDifferential_mem_filtration`, `barDifferential_apply_eq_of_mem_filtration`.
- `Algebra/CoaugmentedBar.lean`: `coaugmentedBarDifferential`
  (`extendReduced barDifferential`, kills the empty word:
  `coaugmentedBarDifferential_one`), `coaugmentedBarDifferential_sq`,
  homogeneity/coderivation instances. This is the differential the module
  and bimodule structures are coderivations *over*.
- `Algebra/CompletedBar.lean`: `completedBarDifferential (𝒜) (c : ℕ)`
  via `CompletedTensorWords.extend`, for algebras with `m n = 0` above
  `c + 1` (`hasLengthBound_coaugmentedBarDifferential`); `..._sq`, `..._unique`.
- `Algebra/DG.lean`: `toAInfinityAlgebra` from `IsNonUnitalDGAlgebra`
  (only `m 1 = d`, `m 2 = mul` nonzero: `toAInfinityAlgebra_m_of_three_le`),
  `toAInfinityStrictHom`, unital variants, and round-trips
  `eq_toAInfinityAlgebra`, `isNonUnitalDGAlgebra_differential`.
- `Algebra/Hom/Basic.lean`: `AInfinityHom` (structure: `barMap` coalgebra
  map of degree 0 intertwining bar differentials + `taylor`,
  `ofTaylor`, `comp`, `linearPart`).
  `Hom/Component.lean`: `suspendedComponent`, `component` (`fₙ`).
  `Hom/Strict.lean`: `AInfinityStrictHom`, `AInfinityStrictUnitalHom`.
  `Hom/{BarDifferential,CoaugmentedBar}.lean`: `coaugmentedBarMap`,
  `coaugmentedBarCoalgHom`. Also `Homotopy`, `Iso`, `Limit`, `Comap`,
  `Cohomology`, `Transformation`, `Unital` subfiles.
- `Algebra/MaurerCartan.lean`: `maurerCartanSum`, `IsMaurerCartan`
  (structure), `isMaurerCartan_iff_taylor`, functoriality under strict maps.
  (Twisting cochains on the algebra side; no twisted *complex* over an
  A-infinity algebra is built from them — see §6.)
- `Algebra/{Unit,Augmentation,Cohomology,CohomologicalUnit,Formal,Minimal,
  Opposite,Map,Gauge,Deformation,Obstruction,Massey,Hochschild,Transfer,
  IntrinsicFormality}.lean`: strict/cohomological units (`StrictUnit`),
  augmentation ideal + reduced algebra, cohomology HDA
  (`cohomologyAInfinityAlgebra`, Kadeishvili-type), transfer/minimal models,
  obstruction theory, Massey products, Hochschild complex.
  Not directly needed for comodules but the transfer machinery
  (`Transfer/Basic`, `Transfer/Perturbation`, `Transfer/Homotopy`,
  `Transfer/Naturality`) is the template for any comodule transfer/minimal-model
  argument.

## 3. Right A-infinity modules (`Module/Right/`)

Primary file `Module/Right/Basic.lean`, unsuspended layer
`Module/Right/Components.lean`, suspension `Module/Right/Suspension.lean`.

- `TauCeti.AInfinityRightModule (AA : AInfinityAlgebra R A) (M)` (`Basic.lean:96`,
  structure) with fields `grading`, `barDifferential`,
  `isHomogeneous_barDifferential`, `isGradedCoderivation_barDifferential`
  (over `AA.coaugmentedBarDifferential`, via
  `Comodule.IsGradedCoderivationOver`), `bar_square_zero`.
  Carrier of the differential is `M ⊗[R] TensorWords R A`, read with total
  grading `barGrading AA grading = (G.shift 1).tensorProduct
  (TensorWords.grading (AA.grading.shift 1))`.
- `AInfinityRightModule.taylor : (M ⊗[R] TensorWords R A) →ₗ[R] M`
  (counit component; suspended operations live on `sM ⊗ (sA)^⊗n`, empty word
  = unary op — hence the *coaugmented* coalgebra is essential).
  `ofBarDifferential` (check `taylor ∘ D = 0` only),
  `barDifferential_sq_iff_taylor_comp_eq_zero`, `taylor_comp_barDifferential`.
- `Components.lean`: `AInfinityRightModule.b` (suspended components
  `b (n+1) = taylor ∘ (of-word-n)`, `b 0 = 0` junk),
  `AInfinityRightModule.m` (unsuspended ops, degree `2 - n`:
  `m_mem_piece`), `gradedCoderiv`, `ofTaylor`, `ofStasheff`,
  `stasheff`/`stasheff_tmul_of_tprod`/`stasheff_arity_one`,
  extensionality `ext_b`/`ext_m`.
- `Suspension.lean`: `AInfinityRightModule.unsuspend` (module-first
  unsuspension via Koszul twists; `unsuspend_apply`,
  `apply_koszulTwist_of_mem`).
- `Hom/Basic.lean`: `AInfinityRightModuleHom` (structure: `barHom` comodule
  map intertwining differentials + `taylor`, `ofTaylor`, `comp`);
  `Hom/{Components,Unsuspended,Equation,Complex,Homotopy,Iso,Cohomology}.lean`:
  suspended/linear components, hom cochain complex `homCochains` +
  `homDifferential` + `homComplex`, homotopies (`Homotopy` structure),
  quasi-isos (`IsQuasiIso`).
- `Category.lean`: `AInfinityRightModuleCat AA` (structure wrapping the
  carrier module), morphisms = `AInfinityRightModuleHom`.
  `DGCategory.lean`: `homComplexData : DGCategoryData R
  (AInfinityRightModuleCat AA)`, `dgHomLinearEquivCochains`,
  `homEquivDGCycles`, `toClosedCategory`. **This is the DG category of
  A-infinity right modules — the natural home of twisted complexes over an
  A-infinity algebra** (see §7).
- `Cohomology.lean`: `differential`, `cochainComplex`, `cycles`,
  `boundaries`, `Cohomology`, `cohomologyEquivHomology`.
  `Free.lean`: `toRightModule` (free module on the algebra).
  `Unit.lean`: `StrictUnit` (structure) for modules.
  `MinimalModel.lean`, `Transfer.lean` (transfer along a contraction;
  bar comodule language), `Restriction/{Basic,DGFunctor}.lean`,
  `Yoneda.lean` (Yoneda embedding via cofree bar comodule maps:
  `yonedaCochain`, `yoneda`, `quasiIso_yonedaEval`).

**No left modules.** There is no `Module/Left/`; handedness exists only on
the bimodule level.

## 4. A-infinity bimodules (`Bimodule/`)

- `TauCeti.AInfinityBimodule (AA) (BB) (M)` (`Bimodule/Basic.lean:183`,
  structure): coderivation on `(TensorWords R A ⊗[R] M) ⊗[R] TensorWords R B`
  with total grading `barGrading`, left law
  `Comodule.IsLeftGradedCoderivationOver` (over `AA`) and right law
  `Comodule.IsGradedCoderivationOver` (over `BB`), square-zero.
  `taylorProj` (two-sided counit), `taylor`, `ofBarDifferential`,
  `barDifferential_sq_iff_taylor_comp_eq_zero`,
  `eq_of_taylorProj_comp_eq`, `ext`.
- `Bimodule/Components.lean`: `b (i j)` (suspended, on
  `(sA)^⊗i ⊗ sM ⊗ (sB)^⊗j`), `m (i j)` (unsuspended).
  `Bimodule/Suspension.lean`: `unsuspend`.
  `Bimodule/Taylor.lean`: `leftTaylor`, `gradedCoderiv`, `ofTaylor`.
- `Bimodule/Diagonal.lean`: `toBimodule : AInfinityBimodule AA AA A`.
- `Bimodule/Hom/{Basic,Components,Cohomology}.lean`: `AInfinityBimoduleHom`
  + `comp`, `Cohomology.lean`: `differential`, `cochainComplex`, `Cohomology`.
- `Bimodule/Cohomology.lean`: same for bimodules.

## 5. Backing layers actually used

- `LinearAlgebra/TensorCoalgebra/`: `ReducedTensorWords` (reduced bar),
  `TensorWords` = coaugmented (`Coaugmented/`), `CompletedTensorWords`
  (`Completed/`), `gradedCoderiv` / `taylorComponent` / `splice` /
  `subword` / filtrations / `OddSquare`.
- `Algebra/Coalgebra/Comodule/`: *ordinary* (coaugmented) coalgebra
  comodules: `Comodule.cofree`, `Comodule.Hom.cofreeLift`,
  `IsGradedCoderivationOver`, `IsLeftGradedCoderivationOver`,
  `GradedCoderivation`, `LeftCoderivation`. The A-infinity bar comodules
  are *these* comodules equipped with square-zero coderivations — the word
  "comodule" in the A-infinity tree always means this bar comodule, never
  an A-infinity comodule in the Anno–Arkhipov–Logvinenko sense.

## 6. DG-category / twisted-complex material elsewhere in Tau Ceti

Unrelated to A-infinity but directly reusable for the twisted-complex goal:

- `CategoryTheory/DG/Twisted/Basic.lean`: `TauCeti.DGTwistedObject R C`
  (structure: object + degree-one `δ` with Maurer–Cartan
  `d δ = dgComp δ δ`), `homComplexData` (differential
  `D f = d f + (-1)^n • dgComp f δ_Y - dgComp δ_X f`), `dgHomEquiv`,
  `embedding` (`X ↦ (X, 0)`), `mapDGTwistedObject`.
- `CategoryTheory/DG/Twisted/OneSided.lean`: `IsOneSided`
  (strictly upper-triangular twist over `DGAdditiveClosure`), `oneSided`
  (the pretriangulated envelope à la Bondal–Kapranov);
  `Pretriangulated.lean`, `Triangle/Triangulated/Cone/Shift/Restrict/Functor.lean`.
- `Algebra/Homology/DG/Twisted/Complex.lean`: `twistedTotalGrading`,
  `twistedDifferential`, `twistedCochainComplex` — twisted complexes of
  *ordinary* modules over a DG algebra (different, concrete sense; possible
  model for the A-infinity analogue).
- `Algebra/Homology/DG/Module/`, `Algebra/Homology/DG/Twisted/`: DG modules,
  spectral sequences, filtrations — background only.

## 7. What is missing (gaps for this project)

1. **A-infinity comodules: absent.** Verified: `grep -rn "AInfinity.*[Cc]omodul"`
  hits only *bar comodule* phrasing inside module/bimodule files
  (`Module/Right/Basic|Category|Transfer`, `Bimodule/Basic|Taylor`,
  `Hom/Complex`, `Restriction/DGFunctor`, `Yoneda`). There is no
  `AInfinityComodule` / `AInfinityBicomodule` structure, no cobar
  construction, no A-infinity coalgebra structure to coact with.
  Per Anno–Arkhipov–Logvinenko (arXiv:2303.11826), the comodule notion needs:
  a cofree cobar *module* carrier (dualize `M ⊗ Tᶜ(sA)` to a cofree
  comodule over the cobar construction), structure quasi-cooperations of
  the dual degree, and the dual Stasheff co-identities. None of this exists;
  even the cobar differential on `T(s⁻¹A)` is missing (only the bar side
  `barDifferential` / `coaugmentedBarDifferential` /
  `completedBarDifferential` exists).
2. **Twisted complexes over A-infinity algebras: absent.** `DGTwistedObject`
  + `IsOneSided` exist for DG categories in general, and
  `Module/Right/DGCategory.lean` exhibits the DG category of A-infinity
  right modules — but nobody has instantiated the former at the latter.
  The Maurer–Cartan file on the algebra side (`Algebra/MaurerCartan.lean`)
  is about algebra elements, not twisting data for complexes of modules.
3. **Left modules: absent.** Only `Module/Right/` exists. A comodule/bicomodule
  theory in the AAL monoidal-DG setting will need the left action as well
  (at minimum the bimodule file already handles two-sided actions, so the
  bimodule pattern is the closer template).
4. **No A-infinity coalgebras/cobimodules.** Nothing to dualize yet; the
  tensor *algebra* (free cobar carrier) side has no A-infinity API.

## 8. Natural extension points

- **Cobar first.** Mirror `Algebra/BarDifferential.lean` +
  `Algebra/CoaugmentedBar.lean` on the tensor algebra: a cobar differential
  from desuspended cooperations. `LinearAlgebra/TensorCoalgebra/` has the
  coalgebra side only; check whether a tensor-algebra derivation layer
  exists before building one.
- **Comodule = mirror of `Module/Right/Basic.lean` + `Components.lean`.**
  Replace the cofree right bar comodule `sM ⊗ Tᶜ(sA)` by the cofree cobar
  comodule, `Comodule.IsGradedCoderivationOver` by its derivation dual,
  and re-run the Taylor-component/square-zero pattern
  (`ofBarDifferential`, `barDifferential_sq_iff_taylor_comp_eq_zero`,
  `b`/`m` components, `unsuspend`). The bimodule two-sided pattern
  (`Bimodule/Basic.lean`, left + right laws) is the template for
  bicomodules.
- **Twisted complexes = instantiate existing DG machinery.**
  `DGTwistedObject R (AInfinityRightModuleCat AA)` + `IsOneSided` gives
  one-sided twisted complexes of A-infinity modules almost for free;
  `Yoneda.lean` (`yoneda`, `quasiIso_yonedaEval`) and
  `MinimalModel.lean`/`Transfer.lean` supply the homological inputs
  (generation, minimal models) such a development would need.
- **Conventions to inherit** (§1): `CommRing R`, `InternalGrading` +
  `.shift 1` for suspension, stored-suspended/derived-unsuspended
  presentation, `taylor_isSuspension`-style bridge lemmas, Koszul signs via
  `koszulTwist`/`negOnePowCast`, Getzler–Jones/Keller references in
  docstrings.

## 9. File inventory (for navigation)

`AInfinity/`: `Algebra.lean`, `Coderivation.lean`, `Stasheff.lean`,
`Algebra/{Augmentation,BarDifferential,CoaugmentedBar,CohomologicalUnit,
Cohomology,CompletedBar,DG,Deformation,Formal,Gauge,IntrinsicFormality,Map,
Massey,MaurerCartan,Minimal,Obstruction,Opposite,Unit}.lean`,
`Algebra/Hom/{BarDifferential,Basic,CoaugmentedBar,Cohomology,Comap,Component,
Homotopy,Iso,Limit,Strict,Transformation,Unital}.lean`,
`Algebra/Hochschild/{Basic,Cohomology,Complex,Normalized}.lean`,
`Algebra/Transfer/{Basic,Cohomology,Heisenberg,Homotopy,Massey,Naturality,
Perturbation}.lean`, `Algebra/IntrinsicFormality/Criterion.lean`,
`Algebra/Massey/Higher.lean`, `Algebra/Obstruction/Invariance.lean`,
`Module/Right/{Basic,Category,Cohomology,Components,DGCategory,Free,
MinimalModel,Suspension,Transfer,Unit,Yoneda}.lean`,
`Module/Right/Hom/{Basic,Cohomology,Complex,Components,Equation,Homotopy,
Iso,Unsuspended}.lean`, `Module/Right/Restriction/{Basic,DGFunctor}.lean`,
`Bimodule/{Basic,Cohomology,Components,Diagonal,Suspension,Taylor}.lean`,
`Bimodule/Hom/{Basic,Cohomology,Components}.lean`.
