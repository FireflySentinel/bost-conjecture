module

public import Bost.Almost.SymmetricHomogeneous
public import Bost.Almost.InducedDiagonalNull

@[expose] public section

noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits Bost.LocallyCompact Bost.KK Bost.Analytic
open scoped ZeroAtInfty

namespace Bost.LieQuotient.SymmetricModel

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] (M : SymmetricModel H)
    {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (α : IsometricAction ℂ H N) [α.PreservesStar] [α.StronglyContinuous]

local instance : MulAction H M.rangeSymGroup.V := MulAction.compHom _ M.toChartGroup

local instance : ContinuousSMul H M.rangeSymGroup.V :=
  MulAction.continuousSMul_compHom (X := M.rangeSymGroup.V) (f := M.toChartGroup) M.continuous_toChartGroup

local instance : IsClosed (M.Ktilde : Set H) := M.isClosed_Ktilde
local instance : LocallyCompactSpace M.Ktilde := M.isClosed_Ktilde.locallyCompactSpace

local instance : SeparableSpace C₀(M.rangeSymGroup.V,N) := by
  let : SecondCountableTopology N := UniformSpace.secondCountable_of_separable N
  infer_instance

open Bost.Lafforgue.Dirac

local notation "A" => actionObject (diagonalC0Action (X := H ⧸ M.Ktilde) α)
local notation "B" => actionObject (diagonalC0Action (X := M.rangeSymGroup.V) α)

def chartCoefficientHom : C₀(M.rangeSymGroup.V,N) →⋆ₙₐ[ℂ] C₀(H ⧸ M.Ktilde,N) where
  toFun f := f.comp M.homogeneousChart.toCocompactMap
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def homogeneousCoefficientHom : C₀(H ⧸ M.Ktilde,N) →⋆ₙₐ[ℂ] C₀(M.rangeSymGroup.V,N) where
  toFun f := f.comp M.homogeneousChart.symm.toCocompactMap
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

omit [T2Space H] [SeparableSpace N] [α.PreservesStar] [α.StronglyContinuous] in
theorem chartCoefficientHom_equivariant (g : H) (f : C₀(M.rangeSymGroup.V,N)) :
    M.chartCoefficientHom (diagonalC0Action α g f) = diagonalC0Action α g (M.chartCoefficientHom f) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change α g (f (M.toChartGroup g⁻¹ • M.homogeneousChart x)) =
    α g (f (M.homogeneousChart (g⁻¹ • x)))
  rw [M.homogeneousChart_smul]

omit [T2Space H] [SeparableSpace N] [α.PreservesStar] [α.StronglyContinuous] in
theorem homogeneousCoefficientHom_equivariant (g : H) (f : C₀(H ⧸ M.Ktilde,N)) :
    M.homogeneousCoefficientHom (diagonalC0Action α g f) = diagonalC0Action α g (M.homogeneousCoefficientHom f) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change α g (f (g⁻¹ • M.homogeneousChart.symm x)) =
    α g (f (M.homogeneousChart.symm (M.toChartGroup g⁻¹ • x)))
  congr 2
  apply M.homogeneousChart.injective
  rw [M.homogeneousChart_smul,M.homogeneousChart.apply_symm_apply,M.homogeneousChart.apply_symm_apply]

def chartCoefficientKKIso : B ≅ A where
  hom := ofHom ⟨M.chartCoefficientHom,M.chartCoefficientHom_equivariant α⟩
  inv := ofHom ⟨M.homogeneousCoefficientHom,M.homogeneousCoefficientHom_equivariant α⟩
  hom_inv_id := by
    rw [← ofHom_comp,← ofHom_id]
    congr 1
    apply EquivHom.ext
    intro f
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact congrArg (fun t => (show C₀(M.rangeSymGroup.V,N) from f) t)
      (M.homogeneousChart.apply_symm_apply x)
  inv_hom_id := by
    rw [← ofHom_comp,← ofHom_id]
    congr 1
    apply EquivHom.ext
    intro f
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact congrArg (fun t => (show C₀(H ⧸ M.Ktilde,N) from f) t)
      (M.homogeneousChart.symm_apply_apply x)

variable [MeasurableSpace M.Ktilde] [BorelSpace M.Ktilde] (μ : MeasureTheory.Measure M.Ktilde)
    [μ.IsHaarMeasure]

include μ in
theorem chartCoefficient_isZero (h : IsZero ((actionObject α).res M.Ktilde)) : IsZero B :=
  (diagonalObject_isZero α M.Ktilde μ h).of_iso (M.chartCoefficientKKIso α)

end Bost.LieQuotient.SymmetricModel
