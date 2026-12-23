module

public import Bost.Almost.GradedChartNull
public import Bost.Almost.GradedCliffordExterior
public import Bost.Almost.GradedCliffordExteriorPositive
public import Bost.Almost.GradedGammaOrdinary
public import Bost.Almost.GradedProductVanishing
public import Bost.Almost.DeRhamPathHomotopy
public import Bost.Almost.GradedChartGammaAbstract
public import Bost.Almost.GradedChartGammaCompact
public import Bost.Criterion.Haar.WeakCondition
public import Bost.KK.Category
public import Bost.KK.Pullback

@[expose] public noncomputable section

open Bost.Analytic Bost.KK Bost.KK.External Bost.KK.External.GradedExterior
open Bost.Lafforgue Bost.Lafforgue.Dirac Bost.Almost Bost.Statement OAI.WeakPureInfiniteness
open CategoryTheory CategoryTheory.Limits TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty ENNReal
open Bost.Lafforgue.Chart (CliffSec)

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q]
    [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (φ : H →* Q) (hφ : Continuous φ) (N : Obj.{0} ℂ H) (μ : Measure H) [IsHaarMeasure μ]

local notation "ν" => N.alg.action
local notation "A" => MinimalTensor ℂ N.alg.carrier
local notation "B" => MinimalTensor (CliffSec V) N.alg.carrier
local instance : Fact (IsCStar ℂ (A)) := ⟨isCStar_of_nonUnitalCStarAlgebra _⟩
local instance : Fact (IsCStar ℂ (B)) := ⟨isCStar_of_nonUnitalCStarAlgebra _⟩
local instance : PartialOrder (A) := CStarAlgebra.spectralOrder _
local instance : StarOrderedRing (A) := CStarAlgebra.spectralOrderedRing _

omit [LocallyCompactSpace Q] [MeasurableSpace H] [BorelSpace H] in
theorem chartGamma_zero_of_eq (s : ℝ) (hs : C.region s 2)
    (c : ContinuousKasparovCycle (minimalAction (trivialComplexAction H) N.alg.action)
      (minimalAction (trivialComplexAction H) N.alg.action))
    (hc : c = ((C.deRhamOrdinaryPhaseCycle hs).pullbackGroupAs φ hφ (trivialComplexAction H)
      (fun _ _ => rfl)).exterior N.alg.action)
    (r : GradedKasparovCycle.{1} (CoefficientGrading.trivial (minimalAction (trivialComplexAction H) N.alg.action))
      (CoefficientGrading.trivial (minimalAction (trivialComplexAction H) N.alg.action)))
    (hR : GradedClassRel c.toTrivialGraded r) (hZ : Subsingleton r.E.hilbert.V) :
    gammaProduct φ hφ N (C.deRhamOrdinaryPhaseCycle hs) = 0 := by
  subst c
  exact gammaProduct_eq_zero_of_gradedClass φ hφ N (C.deRhamOrdinaryPhaseCycle hs) hR hZ

include μ in
theorem exists_gammaProduct_zero_of_identityNull
    (hnull : Bost.LocallyCompact.GradedIdentityNull
      (leftCoefficientGrading ν (κ := C.cliffordPullbackGrading φ))) :
    ∃ s : ℝ, ∃ hs : C.region s 2, gammaProduct φ hφ N (C.deRhamOrdinaryPhaseCycle hs) = 0 := by
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  obtain ⟨s,hs,hp⟩ := C.exists_cliffordExteriorProduct φ hφ ν
  obtain ⟨i,j,hI,hJ,hIJ⟩ := hnull
  let x := C.cliffordEtaExterior φ hφ ν
  let y := C.cliffordDiracExterior hs φ hφ ν
  let z := (C.deRhamOrdinaryExterior hs φ hφ ν).toTrivialGraded
  have hprod : admissibleProduct x y z :=
    ⟨⟨C.cliffordExteriorCreation hs φ hφ ν,hp⟩,
      C.deRhamOrdinaryExterior_selfAdjoint hs φ hφ ν,
      C.deRhamOrdinaryExterior_orbit hs φ hφ ν⟩
  obtain ⟨r,hr,hzr⟩ := gradedProduct_zero_of_identity_null μ x y
    (C.cliffordEtaExterior_selfAdjoint φ hφ ν)
    (C.cliffordDiracExterior_selfAdjoint hs φ hφ ν)
    (C.cliffordEtaExterior_orbit φ hφ ν) hprod hI.some hJ hIJ
  have hc : C.deRhamOrdinaryExterior hs φ hφ ν =
      ((C.deRhamOrdinaryPhaseCycle hs).pullbackGroupAs φ hφ (trivialComplexAction H)
        (fun _ _ => rfl)).exterior N.alg.action := by
    delta Bost.Lafforgue.Chart.deRhamOrdinaryExterior
    rfl
  exact ⟨s,hs,C.chartGamma_zero_of_eq φ hφ N s hs (C.deRhamOrdinaryExterior hs φ hφ ν) hc r hzr hr⟩

end Bost.Lafforgue.Chart

namespace Bost.LieQuotient.SymmetricModel

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] (M : SymmetricModel H)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
    (N : Obj.{0} ℂ H)

local notation "ν" => N.alg.action
local notation "C" => M.chart
local notation "φ" => M.toChartGroup
local notation "hφ" => M.continuous_toChartGroup
local instance : LocallyCompactSpace M.Ktilde := M.isClosed_Ktilde.locallyCompactSpace
local instance : ((ν).pullbackGroup M.Ktilde.subtype).PreservesStar :=
  ⟨fun k a => IsometricAction.PreservesStar.map_star (α := ν) (k:H) a⟩
local instance : ((ν).pullbackGroup M.Ktilde.subtype).StronglyContinuous :=
  IsometricAction.StronglyContinuous.pullbackGroup inferInstance M.Ktilde.subtype continuous_subtype_val

include μ in
theorem exists_chartGammaProduct_zero
    (hK : IsZero (actionObject ((ν).pullbackGroup M.Ktilde.subtype))) :
    ∃ s : ℝ, ∃ hs : (C).region s 2,
      gammaProduct (φ) (hφ) N ((C).deRhamOrdinaryPhaseCycle hs) = 0 :=
  (C).exists_gammaProduct_zero_of_identityNull (φ) (hφ) N μ (M.chartCliffordIdentity_null (ν) hK)


private def chartRestrictedObjectIso :
    N.res M.Ktilde ≅ actionObject ((ν).pullbackGroup M.Ktilde.subtype) := by
  let f : EquivHom (N.res M.Ktilde) (actionObject ((ν).pullbackGroup M.Ktilde.subtype)) :=
    ⟨NonUnitalStarAlgHom.id ℂ N.alg.carrier,fun _ _ => rfl⟩
  let g : EquivHom (actionObject ((ν).pullbackGroup M.Ktilde.subtype)) (N.res M.Ktilde) :=
    ⟨NonUnitalStarAlgHom.id ℂ N.alg.carrier,fun _ _ => rfl⟩
  exact
    { hom := ofHom f
      inv := ofHom g
      hom_inv_id := (ofHom_comp f g).symm.trans (ofHom_id _)
      inv_hom_id := (ofHom_comp g f).symm.trans (ofHom_id _) }

theorem chartHaarVanishing_of_stabilizer_zero
    (hK : IsZero (N.res M.Ktilde)) :
    Bost.Criterion.Haar.vanishingK μ (ν) := by
  by_cases hQ : IsCompact (M.ρ.range : Set (Matrix.GeneralLinearGroup (Fin M.n) ℝ))
  · exact M.chartHaarVanishing_of_stabilizer_zero_compact μ N hK hQ
  exact (M.chart).haarVanishing_of_gammaProduct_zero M.toChartGroup M.continuous_toChartGroup N μ
    M.isProperMap_chartOrbit
    (M.exists_chartGammaProduct_zero μ N (hK.of_iso (M.chartRestrictedObjectIso N).symm))

end Bost.LieQuotient.SymmetricModel
