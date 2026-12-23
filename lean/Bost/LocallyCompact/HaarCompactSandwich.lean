module

public import Bost.LocallyCompact.HaarRegularCompactColumns
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.LocallyCompact

variable {𝕜 G A H : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [R1Space G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarRing A] [CStarRing A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ] [IsInvInvariant μ] [μ.InnerRegularCompactLTTop]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a))

local notation "P" => haarRegularCovariant α μ ρ hρ

omit [R1Space G] [CompleteSpace H] [μ.InnerRegularCompactLTTop] in
omit [NormedSpace ℝ A] [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarRing A] [CStarRing A] [IsScalarTower ℝ 𝕜 H] [μ.IsInvInvariant] in
private theorem compactColumn_homogeneous_ae (F v : C(G, A)) (x r : G) (w : H) :
    ((P).homogeneous r (F r) (compactRegularColumn μ (compactRegularRightField α ρ hρ v x) w) : G → H)
      =ᵐ[μ] fun s => ρ (α s⁻¹ (F r)) (ρ (α (s⁻¹ * r) (v (r⁻¹ * (s * x)))) w) := by
  let V := compactRegularColumn μ (compactRegularRightField α ρ hρ v x) w
  have hV := compactRegularColumn_ae μ (compactRegularRightField α ρ hρ v x) w
  filter_upwards [haarRegularDiagonal_ae α μ ρ hρ (F r) (haarRegularShift (𝕜 := 𝕜) μ r V),
    haarRegularShift_ae (𝕜 := 𝕜) μ r V, (measurePreserving_mul_left μ r⁻¹).quasiMeasurePreserving.ae hV]
    with s hd hs hv
  change (haarRegularDiagonal α μ ρ hρ (F r) (haarRegularShift (𝕜 := 𝕜) μ r V)) s = _
  rw [hd, hs, hv]
  change ρ (α s⁻¹ (F r)) (ρ (α (r⁻¹ * s)⁻¹ (v ((r⁻¹ * s) * x))) w) = _
  rw [mul_inv_rev, inv_inv, mul_assoc]

private def compactSandwichCoeff (u F v : C(G, A)) (x t r : G) : A :=
  u t * α t (F r * α r (v (r⁻¹ * (t⁻¹ * x))))

omit [CompactSpace G] [SecondCountableTopology G] [R1Space G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ A] [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarRing A] [CStarRing A] in
private theorem continuous_compactSandwichCoeff (u F v : C(G, A)) (x : G) :
    Continuous fun p : G × G => compactSandwichCoeff α u F v x p.1 p.2 :=
  (u.continuous.comp continuous_fst).mul (α.continuous_uncurry.comp (continuous_fst.prodMk
    ((F.continuous.comp continuous_snd).mul (α.continuous_uncurry.comp (continuous_snd.prodMk
      (v.continuous.comp (continuous_snd.inv.mul (continuous_fst.inv.mul continuous_const))))))))

omit [NormedSpace ℝ A] [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [IsScalarTower ℝ 𝕜 H] in
omit [R1Space G] [μ.InnerRegularCompactLTTop] in
include hstar in
private theorem compactSandwich_inner_integral (u F v : C(G, A)) (x r : G) (e w : H) :
    ⟪compactRegularColumn μ (compactRegularLeftField ρ hρ u) e,
      (P).homogeneous r (F r) (compactRegularColumn μ (compactRegularRightField α ρ hρ v x) w)⟫_𝕜 =
    ∫ t, ⟪e, ρ (compactSandwichCoeff α u F v x t r) w⟫_𝕜 ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  rw [← integral_inv_eq_self (fun t => ⟪e, ρ (compactSandwichCoeff α u F v x t r) w⟫_𝕜) μ]
  apply integral_congr_ae
  filter_upwards [compactRegularColumn_ae μ (compactRegularLeftField ρ hρ u) e,
    compactColumn_homogeneous_ae α μ ρ hρ F v x r w] with s hu hv
  rw [hu, hv]
  change ⟪ρ (star (u s⁻¹)) e, ρ (α s⁻¹ (F r)) (ρ (α (s⁻¹ * r) (v (r⁻¹ * (s * x)))) w)⟫_𝕜 =
    ⟪e, ρ (u s⁻¹ * α s⁻¹ (F r * α r (v (r⁻¹ * ((s⁻¹)⁻¹ * x))))) w⟫_𝕜
  simp only [hstar, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    inv_inv, map_mul, mul_apply_eq_comp, ← α.mul_apply]

include hstar in
theorem compactHaarConvolution_sandwich (u F v : C(G, A)) (x : G) :
    ρ (compactHaarConvolution α μ u (compactHaarConvolution α μ F v) x) =
    (compactRegularColumn μ (compactRegularLeftField ρ hρ u)).adjoint.comp
      (((P).integratedHaarAlgHom μ (compactHaarClass α μ F)).comp
        (compactRegularColumn μ (compactRegularRightField α ρ hρ v x))) := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left 𝕜
  intro e
  let T : A →L[ℝ] 𝕜 := ((innerSL 𝕜 e).comp
    ((ContinuousLinearMap.apply 𝕜 H w).comp (compactCoefficientCLM ρ hρ))).restrictScalars ℝ
  let U := compactRegularColumn μ (compactRegularLeftField ρ hρ u)
  let V := compactRegularColumn μ (compactRegularRightField α ρ hρ v x)
  let L := (innerSL 𝕜 (U e)).restrictScalars ℝ
  have hF : Integrable (F : G → A) μ :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hintegrated : (P).integratedHaarAlgHom μ (compactHaarClass α μ F) = (P).integratedFunction μ F hF := by
    exact (P).integratedFunction_congr μ (HaarCrossedProduct.integrable (compactHaarClass α μ F)) hF
      (compactHaarClass_ae α μ F)
  change T (compactHaarConvolution α μ u (compactHaarConvolution α μ F v) x) =
    ⟪e, U.adjoint ((P).integratedHaarAlgHom μ (compactHaarClass α μ F) (V w))⟫_𝕜
  rw [ContinuousLinearMap.adjoint_inner_right, hintegrated, (P).integratedFunction_apply]
  change T (compactHaarConvolution α μ u (compactHaarConvolution α μ F v) x) =
    L (∫ r, (P).homogeneous r (F r) (V w) ∂μ)
  rw [← L.integral_comp_comm ((P).integrable_homogeneous_apply μ hF (V w))]
  have hk : Integrable (fun p : G × G => T (compactSandwichCoeff α u F v x p.1 p.2)) (μ.prod μ) :=
    (T.continuous.comp (continuous_compactSandwichCoeff α u F v x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hU : Integrable (fun t => u t * α t (compactHaarConvolution α μ F v (t⁻¹ * x))) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact u.continuous.mul (α.continuous_uncurry.comp (continuous_id.prodMk
      ((compactHaarConvolution α μ F v).continuous.comp (continuous_inv.mul continuous_const))))
  rw [compactHaarConvolution_apply, ← T.integral_comp_comm hU]
  calc
    _ = ∫ t, ∫ r, T (compactSandwichCoeff α u F v x t r) ∂μ ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      let M : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A (u t)).comp ((α.toContinuousLinearMap t).restrictScalars ℝ)
      have hM : Integrable (fun r => F r * α r (v (r⁻¹ * (t⁻¹ * x)))) μ := by
        apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
        exact F.continuous.mul (α.continuous_uncurry.comp (continuous_id.prodMk
          (v.continuous.comp (continuous_inv.mul continuous_const))))
      change T (M (compactHaarConvolution α μ F v (t⁻¹ * x))) =
        ∫ r, T (compactSandwichCoeff α u F v x t r) ∂μ
      rw [compactHaarConvolution_apply]
      exact ((T.comp M).integral_comp_comm hM).symm
    _ = ∫ r, ∫ t, T (compactSandwichCoeff α u F v x t r) ∂μ ∂μ := integral_integral_swap hk
    _ = _ := integral_congr_ae (ae_of_all μ fun r => (compactSandwich_inner_integral α μ ρ hρ hstar u F v x r e w).symm)

include hstar in
theorem compactHaarConvolution_sandwich_norm_le (hiso : ∀ a, ‖ρ a‖ = ‖a‖) (u F v : C(G, A)) (x : G) :
    ‖compactHaarConvolution α μ u (compactHaarConvolution α μ F v) x‖ ≤
      ‖u‖ * ‖(P).integratedHaarAlgHom μ (compactHaarClass α μ F)‖ * ‖v‖ := by
  let U := compactRegularColumn μ (compactRegularLeftField ρ hρ u)
  let V := compactRegularColumn μ (compactRegularRightField α ρ hρ v x)
  let R := (P).integratedHaarAlgHom μ (compactHaarClass α μ F)
  have hU : ‖U.adjoint‖ ≤ ‖u‖ := (ContinuousLinearMap.adjoint.norm_map U).le.trans
    ((norm_compactRegularColumn_le μ _).trans (norm_compactRegularLeftField_le ρ hρ u))
  have hV : ‖V‖ ≤ ‖v‖ :=
    (norm_compactRegularColumn_le μ _).trans (norm_compactRegularRightField_le α ρ hρ v x)
  rw [← hiso, compactHaarConvolution_sandwich α μ ρ hρ hstar]
  change ‖U.adjoint.comp (R.comp V)‖ ≤ ‖u‖ * ‖R‖ * ‖v‖
  calc
    _ ≤ ‖U.adjoint‖ * ‖R.comp V‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖u‖ * (‖R‖ * ‖v‖) := mul_le_mul hU
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

include hstar in
theorem compactHaarClass_sandwich_norm_le (hiso : ∀ a, ‖ρ a‖ = ‖a‖) (u F v : C(G, A)) :
    ‖compactHaarClass α μ u * (compactHaarClass α μ F * compactHaarClass α μ v)‖ ≤
      ‖u‖ * ‖(P).integratedHaarAlgHom μ (compactHaarClass α μ F)‖ * ‖v‖ := by
  let f := compactHaarConvolution α μ u (compactHaarConvolution α μ F v)
  rw [← compactHaarClass_mul, ← compactHaarClass_mul, HaarCrossedProduct.norm_eq]
  change (∫ g, ‖(compactHaarClass α μ f) g‖ ∂μ) ≤ _
  have he : (fun g => ‖(compactHaarClass α μ f) g‖) =ᵐ[μ] (fun g => ‖f g‖) :=
    (compactHaarClass_ae α μ f).fun_comp norm
  rw [integral_congr_ae he]
  calc
    _ ≤ ∫ _ : G, ‖u‖ * ‖(P).integratedHaarAlgHom μ (compactHaarClass α μ F)‖ * ‖v‖ ∂μ :=
      integral_mono (f.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const _) (compactHaarConvolution_sandwich_norm_le α μ ρ hρ hstar hiso u F v)
    _ = _ := by simp

end Bost.LocallyCompact
