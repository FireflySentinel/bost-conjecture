module

public import Bost.Analytic.ContinuousCStarMatrix
public import Bost.LocallyCompact.HaarReducedPath
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped unitInterval ENNReal

open scoped Bost.LocallyCompact

namespace Bost.LocallyCompact

open Analytic

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B]
    (β : IsometricAction ℂ G B) [β.StronglyContinuous] [β.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : PartialOrder B := CStarAlgebra.spectralOrder B
local instance : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
local instance : PartialOrder C(I, B) := CStarAlgebra.spectralOrder C(I, B)
local instance : StarOrderedRing C(I, B) := CStarAlgebra.spectralOrderedRing C(I, B)

local notation "βI" => sectionAction (J := I) β
local notation "PathAlg" => UniversalReducedHaarCrossedProduct (βI) μ
local notation "FiberAlg" => UniversalReducedHaarCrossedProduct β μ
local notation "d" => reducedHaarPathEvaluation β μ

local instance : NonUnitalCStarAlgebra ↥(FiberAlg) := universalReducedHaarCStarAlgebra β μ
local instance : NormedAddCommGroup ↥(FiberAlg) := inferInstance

def haarEvaluationAt (t : I) : HaarCrossedProduct (βI) μ →ₙₐ[ℂ] HaarCrossedProduct β μ :=
  HaarCrossedProduct.mapCoefficients (sectionEvaluationStarHom (𝕜 := ℂ) (B := B) t).toNonUnitalAlgHom
    (ContinuousMap.evalCLM ℂ (M := B) t).continuous (sectionEvaluationStarHom_equivariant β t)


omit [T2Space G] [LocallyCompactSpace G] [β.PreservesStar] [μ.InnerRegular] in
theorem sectionEvaluation_compLpL (t : I) (f : HaarCrossedProduct (βI) μ) :
    (ContinuousMap.evalCLM ℂ (M := B) t).compLpL 1 μ (f : Lp C(I, B) 1 μ) =
      (haarEvaluationAt β μ t f : HaarCrossedProduct β μ) := by
  let L := ContinuousMap.evalCLM ℂ (M := B) t
  have h₁ : (L.compLpL 1 μ (f : Lp C(I, B) 1 μ) : G → B) =ᵐ[μ] fun g => (f g) t :=
    L.coeFn_compLpL (f : Lp C(I, B) 1 μ)
  have h₂ : (haarEvaluationAt β μ t f : G → B) =ᵐ[μ] fun g => (f g) t :=
    HaarCrossedProduct.coe_mapCoefficients (sectionEvaluationStarHom (𝕜 := ℂ) (B := B) t).toNonUnitalAlgHom
      L.continuous (sectionEvaluationStarHom_equivariant β t) f
  exact Lp.ext (h₁.trans h₂.symm)

theorem norm_reducedHaarPathEvaluation_le (a : PathAlg) : ‖(d) a‖ ≤ ‖a‖ := by
  apply (ContinuousMap.norm_le ((d) a) (norm_nonneg a)).mpr
  intro t
  let f (t : I) : C(I, B) →⋆ₙₐ[ℂ] B := sectionEvaluationStarHom t
  have hf (t : I) (g : G) (b : C(I, B)) : f t ((βI) g b) = β g (f t b) :=
    sectionEvaluationStarHom_equivariant β t g b
  have h := norm_reducedHaarFamilyAt_le (α := βI) (β := β) (T := I) μ f hf t a
  exact h

theorem continuous_reducedHaarPathEvaluation : Continuous (d) :=
  AddMonoidHomClass.continuous_of_bound (d) 1 (fun a =>
    (norm_reducedHaarPathEvaluation_le β μ a).trans_eq (one_mul _).symm)

private theorem norm_regularIntegral_le_path (f : HaarCrossedProduct (βI) μ) :
    ‖universalRegularHaarComparison (βI) μ f‖ ≤ ‖(d) (universalRegularHaarComparison (βI) μ f)‖ := by
  let a := universalRegularHaarComparison (βI) μ f
  let F := (d) a
  change ‖(regularHaarRepresentation (βI) μ (faithfulCoefficientRepresentation C(I, B))).integratedHaar μ
    (f : Lp C(I, B) 1 μ)‖ ≤ ‖F‖
  apply norm_haarRegular_le_of_cellMatrices (βI) μ _ _ _ (norm_nonneg F)
  intro N hN hDec S hS hfin hdisj
  let M := haarRegularCellMatrix (βI) μ S (f : Lp C(I, B) 1 μ)
  change ‖M‖ ≤ ‖F‖
  rw [← norm_continuousCStarMatrix M]
  apply (ContinuousMap.norm_le (continuousCStarMatrix M) (norm_nonneg F)).mpr
  intro t
  let fₜ := haarEvaluationAt β μ t f
  let Mₜ := haarRegularCellMatrix β μ S (fₜ : Lp B 1 μ)
  have hM : continuousCStarMatrix M t = Mₜ := by
    apply CStarMatrix.ext
    intro i j
    rw [continuousCStarMatrix_apply]
    let k := (Real.sqrt (μ.real (S i)))⁻¹ * (Real.sqrt (μ.real (S j)))⁻¹
    change (ContinuousMap.evalCLM ℂ t) (k • haarRegularCellCoefficient (βI) μ (S i) (S j) f) =
      k • haarRegularCellCoefficient β μ (S i) (S j) fₜ
    let L := ContinuousMap.evalCLM ℂ (M := B) t
    have hb := map_haarRegularCellCoefficient (βI) μ β L
      (sectionEvaluationStarHom_equivariant β t) (hS j) (hfin i) (f : Lp C(I, B) 1 μ)
    have hc := congrArg (fun a : Lp B 1 μ => haarRegularCellCoefficient β μ (S i) (S j) a)
      (sectionEvaluation_compLpL β μ t f)
    exact (LinearMapClass.map_smul_of_tower L k _).trans (congrArg (k • ·) (hb.trans hc))
  have hF : F t = universalRegularHaarComparison β μ fₜ :=
    (reducedHaarPathEvaluation_apply β μ t a).trans
      (universalReducedHaarMap_apply μ (sectionEvaluationStarHom (𝕜 := ℂ) (B := B) t)
        (sectionEvaluationStarHom_equivariant β t) f)

  rw [hM, ← norm_faithfulCoefficientMatrix (faithfulCoefficientRepresentation B)
    (faithfulCoefficientRepresentation_injective B) Mₜ]
  exact (norm_haarRegularFiniteCompression_le β μ (faithfulCoefficientRepresentation B) S hS hfin hdisj
    (fₜ : Lp B 1 μ)).trans ((congrArg norm hF).symm.trans_le (ContinuousMap.norm_coe_le_norm F t))

theorem norm_reducedHaarPathEvaluation (a : PathAlg) : ‖(d) a‖ = ‖a‖ := by
  have hClosed : IsClosed {x : ↥PathAlg | ‖(d) x‖ = ‖x‖} :=
    isClosed_eq (continuous_reducedHaarPathEvaluation β μ).norm continuous_norm
  apply closure_minimal _ hClosed (denseRange_universalRegularHaarComparison (βI) μ a)
  rintro _ ⟨f,rfl⟩
  exact le_antisymm (norm_reducedHaarPathEvaluation_le β μ _)
    (norm_regularIntegral_le_path β μ f)

theorem isometry_reducedHaarPathEvaluation : Isometry (d) :=
  AddMonoidHomClass.isometry_of_norm (d) (norm_reducedHaarPathEvaluation β μ)

end Bost.LocallyCompact
