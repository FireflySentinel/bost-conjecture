module

public import Bost.KK.Orbit.OpenSubgroupHaarCorner

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty ENNReal
open CategoryTheory MeasureTheory MeasureTheory.Measure Set Filter Topology

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] Obj.res Obj.pullback StarObj

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [SigmaFinite μ] [μ.InnerRegular]
  (U : OpenSubgroup G) (X : Obj.{u} 𝕜 U)

local notation "A" => X.alg.carrier
local notation "ν" => openSubgroupMeasure μ U
local notation "β" => indAction U X
local notation "L" => GAlgebra.Crossed ν X.alg
local notation "R" => GAlgebra.Crossed μ (Obj.alg (indObj U X))
local notation "o" => origin U
local notation "rep₀" => representatives U

def coefficientEval (i : Cosets U) : C₀(Cosets U,A) →L[𝕜] A :=
  { toFun := fun a => a i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := (BoundedContinuousFunction.evalCLM 𝕜 i).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous }

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [IsHaarMeasure μ] [SigmaFinite μ] [μ.InnerRegular] in
theorem restrict_ae {p : G → Prop} (h : ∀ᵐ g ∂μ, p g) : ∀ᵐ k : U ∂ν, p (k : G) :=
  (ae_restrict_iff_subtype (μ := μ) (s := (U : Set G)) U.isOpen.measurableSet (p := p)).mp (ae_restrict_of_ae h)

omit [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular] in
theorem integrable_baseExtract (a : R) : Integrable (fun k : U => a k o) ν := by
  have hi : Integrable (fun k : U => a k) ν :=
    (integrableOn_iff_comap_subtypeVal U.isOpen.measurableSet).mp a.integrable.integrableOn
  exact (coefficientEval U X o).integrable_comp hi

def baseExtractRaw (a : R) : L := ofIntegrable (fun k : U => a k o) (integrable_baseExtract μ U X a)

omit [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular] in
theorem coe_baseExtractRaw (a : R) : baseExtractRaw μ U X a =ᵐ[ν] fun k => a k o :=
  coe_ofIntegrable _ _

omit [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular] in
theorem norm_baseExtractRaw (a : R) : ‖baseExtractRaw μ U X a‖ ≤ ‖a‖ := by
  rw [norm_eq, norm_eq a, integral_congr_ae ((coe_baseExtractRaw μ U X a).mono fun _ h => congrArg norm h)]
  calc
    _ ≤ ∫ k : U, ‖a k‖ ∂ν := by
      have hi : Integrable (fun k : U => a k) ν :=
        (integrableOn_iff_comap_subtypeVal U.isOpen.measurableSet).mp a.integrable.integrableOn
      exact integral_mono (integrable_baseExtract μ U X a).norm hi.norm
        (fun k => (a k).toBCF.norm_coe_le_norm o)
    _ = ∫ g in (U : Set G), ‖a g‖ ∂μ := by
      rw [← map_openSubgroupMeasure μ U]
      exact ((LocallyCompact.subgroupMeasurableEmbedding U).integral_map (fun g => ‖a g‖)).symm
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => norm_nonneg _) a.integrable.norm

abbrev baseExtract : R →L[𝕜] L :=
  ({ toFun := baseExtractRaw μ U X
     map_add' a b := by
       apply HaarCrossedProduct.ext
       filter_upwards [coe_baseExtractRaw μ U X (a+b),coe_baseExtractRaw μ U X a,coe_baseExtractRaw μ U X b,
         coe_add (baseExtractRaw μ U X a) (baseExtractRaw μ U X b),restrict_ae μ U (coe_add a b)]
         with k hab ha hb he hk
       change baseExtractRaw μ U X (a+b) k = (baseExtractRaw μ U X a + baseExtractRaw μ U X b) k
       calc
         _ = (a+b) k o := hab
         _ = a k o + b k o := congrArg (fun f : C₀(Cosets U,A) => f o) hk
         _ = _ := (he.trans (congrArg₂ (· + ·) ha hb)).symm
     map_smul' r a := by
       apply HaarCrossedProduct.ext
       filter_upwards [coe_baseExtractRaw μ U X (r • a),coe_baseExtractRaw μ U X a,
         coe_smul r (baseExtractRaw μ U X a),restrict_ae μ U (coe_smul r a)] with k hra ha he hk
       change baseExtractRaw μ U X (r • a) k = (r • baseExtractRaw μ U X a) k
       calc
         _ = (r • a) k o := hra
         _ = r • a k o := congrArg (fun f : C₀(Cosets U,A) => f o) hk
         _ = _ := (he.trans (congrArg (r • ·) ha)).symm } : R →ₗ[𝕜] L).mkContinuous 1
    (fun a => by change ‖baseExtractRaw μ U X a‖ ≤ 1 * ‖a‖; rw [one_mul]; exact norm_baseExtractRaw μ U X a)

omit [μ.InnerRegular] in
theorem baseExtract_baseHaar (a : L) : baseExtract μ U X (baseHaar μ U X a) = a := by
  apply HaarCrossedProduct.ext
  filter_upwards [coe_baseExtractRaw μ U X (baseHaar μ U X a),
    restrict_ae μ U (baseHaar_coe μ U X a)] with k hk he
  change baseExtractRaw μ U X (baseHaar μ U X a) k = a k
  rw [hk,he,extendSubgroupFun_coe]
  exact ite_eq_left rfl

def cornerExtract (i j : Cosets U) : R →L[𝕜] L :=
  (baseExtract μ U X).comp
    (changeFrameEquiv β μ (rep₀ i)⁻¹ (rep₀ j)⁻¹).toContinuousLinearEquiv.toContinuousLinearMap

theorem cornerExtract_entry (i j : Cosets U) (a : L) :
    cornerExtract μ U X i j (cornerEntry μ U X i j a) = a := by
  change baseExtract μ U X (changeFrame β μ (rep₀ i)⁻¹ (rep₀ j)⁻¹
    (changeFrame β μ (rep₀ i) (rep₀ j) (baseHaar μ U X a))) = a
  rw [changeFrame_comp,inv_mul_cancel,inv_mul_cancel,changeFrame_one,baseExtract_baseHaar]

end Bost.KK.Orbit
