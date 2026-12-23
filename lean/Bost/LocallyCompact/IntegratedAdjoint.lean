module

public import Bost.LocallyCompact.IntegratedRepresentation
public import Bost.LocallyCompact.HaarInvolution
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

namespace Bost.LocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

theorem integral_modular_smul_comp_inv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (q : G → V) :
    (∫ g, (modularCharacter g : ℝ) • q g⁻¹ ∂μ) = ∫ g, q g ∂μ := by
  let f (g : G) := (modularCharacter g⁻¹ : ℝ) • q g
  calc
    (∫ g, (modularCharacter g : ℝ) • q g⁻¹ ∂μ) = ∫ g, f g⁻¹ ∂μ := by simp [f]
    _ = ∫ g, f g ∂(μ.map fun g : G => g⁻¹) :=
      ((MeasurableEquiv.inv G).measurableEmbedding.integral_map f).symm
    _ = ∫ g, q g ∂μ := by
      rw [map_inv_eq_withDensity_modular μ, integral_withDensity_eq_integral_toReal_smul
        measurable_modularDensity (ae_of_all _ fun g => ENNReal.coe_lt_top) f]
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      change (modularDensity g).toReal • ((modularCharacter g⁻¹ : ℝ) • q g) = q g
      have hd : (modularCharacter g : ℝ) * (modularCharacter g⁻¹ : ℝ) = 1 := by
        rw [← NNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, NNReal.coe_one]
      simp only [modularDensity, ENNReal.coe_toReal, smul_smul, hd, one_smul]

end Bost.LocallyCompact

namespace Bost.Analytic.CovariantRepresentation

open LocallyCompact

variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [StarRing A] [CStarRing A] [StarModule ℝ A]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
    {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] [α.PreservesStar]
    (P : CovariantRepresentation α V) [P.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [CStarRing A] [StarModule ℝ A] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [α.StronglyContinuous] [α.PreservesStar] [P.StronglyContinuous] in
private theorem homogeneous_star (hU : ∀ g, star (P.group g) = P.group g⁻¹)
    (hπ : ∀ a, star (P.representation a) = P.representation (star a)) (g : G) (a : A) :
    star (P.homogeneous g a) = P.homogeneous g⁻¹ (α g⁻¹ (star a)) := by
  rw [homogeneous, star_mul, hU, hπ, P.covariant]
  rfl

omit [StarModule ℝ A] [α.PreservesStar] in
theorem integratedHaarAlgHom_star (hU : ∀ g, star (P.group g) = P.group g⁻¹)
    (hπ : ∀ a, star (P.representation a) = P.representation (star a)) (f : HaarCrossedProduct α μ) :
    P.integratedHaarAlgHom μ (star f) = star (P.integratedHaarAlgHom μ f) := by
  let F : G → A := fun g => f g
  have hf : Integrable F μ := f.integrable
  have hsf := integrable_starRepresentative α μ hf
  have hcoe : (star f : HaarCrossedProduct α μ) =ᵐ[μ] starRepresentative α F :=
    HaarCrossedProduct.coe_star α μ f
  change P.integratedFunction μ (↑↑(star f : HaarCrossedProduct α μ)) (star f).integrable =
    star (P.integratedFunction μ F hf)
  rw [P.integratedFunction_congr μ (star f).integrable hsf hcoe, ContinuousLinearMap.star_eq_adjoint]
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [integratedFunction_apply]
  change (innerSLFlip 𝕜 y) _ = _
  rw [← (innerSLFlip 𝕜 y).integral_comp_commSL (fun r c => by
    simp only [starRingEnd_apply, star_smul, star_trivial]) (P.integrable_homogeneous_apply μ hsf x),
    ← integral_inner (P.integrable_homogeneous_apply μ hf y) x]
  simp only [innerSLFlip_apply_apply]
  calc
    _ = ∫ g, (modularCharacter g : ℝ) • ⟪x, P.homogeneous g⁻¹ (F g⁻¹) y⟫_𝕜 ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      have hs (a : A) (r : ℝ) : P.homogeneous g (r • a) x = r • P.homogeneous g a x := by
        simp only [homogeneous, LinearMapClass.map_smul_of_tower P.representation r a, smul_mul_assoc,
          _root_.smul_apply]
      rw [starRepresentative, hs, inner_smul_left_eq_star_smul]
      simp only [starRingEnd_apply, star_trivial]
      have h := P.homogeneous_star hU hπ g⁻¹ (F g⁻¹)
      rw [inv_inv] at h
      rw [← h, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = _ := integral_modular_smul_comp_inv μ (fun g => ⟪x, P.homogeneous g (F g) y⟫_𝕜)

end Bost.Analytic.CovariantRepresentation
