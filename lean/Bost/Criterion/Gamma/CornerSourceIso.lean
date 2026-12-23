module

public import Bost.Criterion.Gamma.CornerSpace

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace TensorProduct CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

variable (D : Obj.{max u v} ℂ G)

local notation "H" => essentialHilbert D

local notation "ρ" => essentialCoefficient D

local notation "K₀" => ModuleRep.space (Regular.coeffModule μ D) (essentialHilbert D)
  (essentialCoefficient D)

def sourceIsometry : Lp H 2 μ →L[ℂ] Lp (cornerHilbert μ D) 2 μ := (cornerSecond μ D).compLpL 2 μ

def sourceCoisometry : Lp (cornerHilbert μ D) 2 μ →L[ℂ] Lp H 2 μ :=
  (adjoint (cornerSecond μ D)).compLpL 2 μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem sourceCoisometry_isometry (F : Lp H 2 μ) :
    sourceCoisometry μ D (sourceIsometry μ D F) = F := by
  have h : ∀ z : H, adjoint (cornerSecond μ D) (cornerSecond μ D z) = z := fun z =>
    DFunLike.congr_fun ((norm_map_iff_adjoint_comp_self (cornerSecond μ D)).mp
      (norm_secondIsometry μ D)) z
  refine Lp.ext ?_
  filter_upwards [(adjoint (cornerSecond μ D)).coeFn_compLpL (p := 2) (μ := μ)
      (sourceIsometry μ D F),
    (cornerSecond μ D).coeFn_compLpL (p := 2) (μ := μ) F] with t h₁ h₂
  change (adjoint (cornerSecond μ D)).compLpL 2 μ (sourceIsometry μ D F) t = F t
  rw [h₁]
  change adjoint (cornerSecond μ D) ((cornerSecond μ D).compLpL 2 μ F t) = F t
  rw [h₂, h]

end Bost.Criterion.Gamma
