module

public import Bost.LocallyCompact.HaarRegularRightMultiplier

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.LocallyCompact

variable {G B H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ G B} [β.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local notation "hB" => NonUnitalStarAlgHom.norm_apply_le ρ
local notation "P" => haarRegularCovariant β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ) (hB)

omit [μ.InnerRegular] in
theorem regularDiagonalLeft_integrated (T : B) (f : HaarCrossedProduct β μ) :
    (P).integratedHaarAlgHom μ (leftMultiplierL1 μ (ContinuousLinearMap.mul ℂ B T) f) =
      (P).representation T * (P).integratedHaarAlgHom μ f := by
  let R := (P).representation T
  let F := leftMultiplierL1 μ (ContinuousLinearMap.mul ℂ B T) f
  apply ContinuousLinearMap.ext
  intro x
  change (∫ g, (P).homogeneous g (F g) x ∂μ) = R (∫ g, (P).homogeneous g (f g) x ∂μ)
  rw [← R.integral_comp_comm ((P).integrable_homogeneous_apply μ f.integrable x)]
  apply integral_congr_ae
  filter_upwards [HaarCrossedProduct.coe_ofIntegrable (α := β) (fun g => T * f g)
    ((ContinuousLinearMap.mul ℂ B T).integrable_comp f.integrable)] with g hg
  change F g = T*f g at hg
  rw [hg,Analytic.CovariantRepresentation.homogeneous,map_mul]
  rfl

def diagonalCommutatorHaarL1 (T : B) (f : HaarCrossedProduct β μ) : HaarCrossedProduct β μ :=
  leftMultiplierL1 μ (ContinuousLinearMap.mul ℂ B T) f - rightMultiplierHaarL1 μ T f

omit [T2Space G] [LocallyCompactSpace G] [μ.InnerRegular] in
theorem diagonalCommutatorHaarL1_ae (T : B) (f : HaarCrossedProduct β μ) :
    (diagonalCommutatorHaarL1 μ T f : G → B) =ᵐ[μ] fun g => T*f g - f g*β g T := by
  let a := leftMultiplierL1 μ (ContinuousLinearMap.mul ℂ B T) f
  let b := rightMultiplierHaarL1 μ T f
  have h := Lp.coeFn_sub (show Lp B 1 μ from a) (show Lp B 1 μ from b)
  exact h.trans ((HaarCrossedProduct.coe_ofIntegrable (α := β) (fun g => T * f g)
    ((ContinuousLinearMap.mul ℂ B T).integrable_comp f.integrable)).sub (rightMultiplierHaarL1_ae μ T f))

omit [μ.InnerRegular] in
theorem diagonalCommutatorHaarL1_integrated (T : B) (f : HaarCrossedProduct β μ) :
    (P).integratedHaarAlgHom μ (diagonalCommutatorHaarL1 μ T f) =
      (P).representation T * (P).integratedHaarAlgHom μ f -
        (P).integratedHaarAlgHom μ f * (P).representation T := by
  rw [diagonalCommutatorHaarL1,map_sub,regularDiagonalLeft_integrated μ ρ,regularRightMultiplier_integrated μ ρ]

end Bost.LocallyCompact
