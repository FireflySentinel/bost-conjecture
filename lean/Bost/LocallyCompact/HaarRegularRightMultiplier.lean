module

public import Bost.LocallyCompact.HaarRegularMultiplier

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
local notation "S" => haarRegularCovariant β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ) (hB)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [μ.IsHaarMeasure] [μ.InnerRegular]
    [SFinite μ] in
theorem integrable_rightMultiplier (T : B) (f : HaarCrossedProduct β μ) :
    Integrable (fun g => f g * β g T) μ := by
  have h := f.integrable.norm.mul_const ‖T‖
  refine h.mono' (f.integrable.1.mul ((IsometricAction.StronglyContinuous.continuous_orbit (α := β) T).aestronglyMeasurable)) ?_
  exact ae_of_all _ fun g => (norm_mul_le _ _).trans_eq (by rw [β.norm_apply])

def rightMultiplierHaarL1 (T : B) (f : HaarCrossedProduct β μ) : HaarCrossedProduct β μ :=
  HaarCrossedProduct.ofIntegrable (fun g => f g * β g T) (integrable_rightMultiplier μ T f)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem rightMultiplierHaarL1_ae (T : B) (f : HaarCrossedProduct β μ) :
    (rightMultiplierHaarL1 μ T f : G → B) =ᵐ[μ] fun g => f g * β g T :=
  HaarCrossedProduct.coe_ofIntegrable _ _

omit [T2Space G] [LocallyCompactSpace G] [μ.InnerRegular] [SFinite μ] [IsScalarTower ℝ ℂ H] in
private theorem regularRightMultiplier_homogeneous (g : G) (a T : B) :
    (S).homogeneous g (a * β g T) = (S).homogeneous g a * (S).representation T := by
  simp only [Analytic.CovariantRepresentation.homogeneous, map_mul, mul_assoc, (S).covariant]

omit [μ.InnerRegular] in
theorem regularRightMultiplier_integrated (T : B) (f : HaarCrossedProduct β μ) :
    (S).integratedHaarAlgHom μ (rightMultiplierHaarL1 μ T f) =
      (S).integratedHaarAlgHom μ f * (S).representation T := by
  apply ContinuousLinearMap.ext
  intro v
  let k := rightMultiplierHaarL1 μ T f
  change (∫ g, (S).homogeneous g (k g) v ∂μ) =
    ∫ g, (S).homogeneous g (f g) ((S).representation T v) ∂μ
  apply integral_congr_ae
  filter_upwards [rightMultiplierHaarL1_ae μ T f] with g hg
  change k g = f g * β g T at hg
  rw [hg,regularRightMultiplier_homogeneous μ ρ g]
  rfl

end Bost.LocallyCompact
