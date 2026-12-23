module

public import Bost.LocallyCompact.HaarPairOperators

@[expose] public section

noncomputable section
open scoped ENNReal
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open Bost.Analytic

namespace Bost.LocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem haarWeightRatio_cocycle (L : ContinuousLength G) (g k r : G) :
    haarWeightRatio L g k * haarWeightRatio L (g * k) r =
      haarWeightRatio L k r * haarWeightRatio L g (k * r) := by
  simp only [haarWeightRatio, ContinuousLength.weight, mul_assoc]
  field_simp

namespace HaarBilinearKernel

variable {𝕜 V₁ V₂ V₃ W₁ W₂ Z : Type*} [RCLike 𝕜] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁]
    [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
    [NormedAddCommGroup V₃] [NormedSpace 𝕜 V₃]
    [NormedAddCommGroup W₁] [NormedSpace 𝕜 W₁] [NormedSpace ℝ W₁] [IsScalarTower ℝ 𝕜 W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [NormedSpace 𝕜 W₂] [NormedSpace ℝ W₂] [IsScalarTower ℝ 𝕜 W₂] [CompleteSpace W₂]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [NormedSpace ℝ Z] [IsScalarTower ℝ 𝕜 Z] [CompleteSpace Z]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (L : ContinuousLength G)
    (P : HaarBilinearKernel G 𝕜 V₁ V₂ W₁) (Q : HaarBilinearKernel G 𝕜 W₁ V₃ Z)
    (R : HaarBilinearKernel G 𝕜 V₂ V₃ W₂) (S : HaarBilinearKernel G 𝕜 V₁ W₂ Z)

private def triple (x : G → V₁) (y : G → V₂) (z : G → V₃) (a : (G × G) × G) : Z :=
  (haarWeightRatio L a.1.1 a.1.2 * haarWeightRatio L (a.1.1 * a.1.2) a.2) •
    Q.action (a.1.1 * a.1.2, a.2) (P.action a.1 (x a.1.1) (y a.1.2)) (z a.2)

omit [NormedSpace ℝ W₁] [IsScalarTower ℝ 𝕜 W₁] [CompleteSpace W₁] [IsScalarTower ℝ 𝕜 Z] [CompleteSpace Z] [μ.IsMulLeftInvariant] [SFinite μ] in
private theorem triple_integrable {x : G → V₁} {y : G → V₂} {z : G → V₃}
    (hx : Integrable x μ) (hy : Integrable y μ) (hz : Integrable z μ) :
    Integrable (triple L P Q x y z) ((μ.prod μ).prod μ) := by
  let ν := (μ.prod μ).prod μ
  have hfst := quasiMeasurePreserving_fst (μ := μ.prod μ) (ν := μ)
  have hx' : AEStronglyMeasurable (fun a : (G × G) × G => x a.1.1) ν :=
    (hx.1.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).comp_quasiMeasurePreserving hfst
  have hy' : AEStronglyMeasurable (fun a : (G × G) × G => y a.1.2) ν :=
    (hy.1.comp_quasiMeasurePreserving quasiMeasurePreserving_snd).comp_quasiMeasurePreserving hfst
  have hz' : AEStronglyMeasurable (fun a : (G × G) × G => z a.2) ν :=
    hz.1.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
  have hP := P.continuous_eval.comp_aestronglyMeasurable
    (measurable_fst.aestronglyMeasurable.prodMk (hx'.prodMk hy'))
  have hc : Continuous fun a : (G × G) × G => (a.1.1 * a.1.2, a.2) :=
    (continuous_fst.fst.mul continuous_fst.snd).prodMk continuous_snd
  have hQ := Q.continuous_eval.comp_aestronglyMeasurable (hc.aestronglyMeasurable.prodMk (hP.prodMk hz'))
  have hw := ((continuous_haarWeightRatio L).comp continuous_fst).mul
    ((continuous_haarWeightRatio L).comp hc)
  refine (((hx.norm.mul_prod hy.norm).mul_prod hz.norm).const_mul (Q.bound * P.bound)).mono'
    (hw.aestronglyMeasurable.smul hQ) (ae_of_all _ fun a => ?_)
  have hn := mul_nonneg (haarWeightRatio_nonneg L a.1.1 a.1.2) (haarWeightRatio_nonneg L (a.1.1 * a.1.2) a.2)
  have hle : haarWeightRatio L a.1.1 a.1.2 * haarWeightRatio L (a.1.1 * a.1.2) a.2 ≤ 1 :=
    (mul_le_of_le_one_left (haarWeightRatio_nonneg L (a.1.1 * a.1.2) a.2)
      (haarWeightRatio_le_one L a.1.1 a.1.2)).trans (haarWeightRatio_le_one L (a.1.1 * a.1.2) a.2)
  simp only [triple, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  refine (mul_le_of_le_one_left (norm_nonneg _) hle).trans ((Q.norm_action_le _ _ _ _).trans ?_)
  calc
    _ ≤ Q.bound * ((P.bound * (‖x a.1.1‖ * ‖y a.1.2‖)) * ‖z a.2‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (P.norm_action_le _ _ _ _) (norm_nonneg _)) Q.bound_nonneg
    _ = _ := by ring

private def tripleEndpoint (x : G → V₁) (y : G → V₂) (z : G → V₃) (h : G) (a : G × G) : Z :=
  triple L P Q x y z (a, a.2⁻¹ * (a.1⁻¹ * h))

omit [NormedSpace ℝ W₁] [IsScalarTower ℝ 𝕜 W₁] [CompleteSpace W₁] [IsScalarTower ℝ 𝕜 Z] [CompleteSpace Z] in
private theorem tripleEndpoint_integrable_ae {x : G → V₁} {y : G → V₂} {z : G → V₃}
    (hx : Integrable x μ) (hy : Integrable y μ) (hz : Integrable z μ) :
    ∀ᵐ h ∂μ, Integrable (tripleEndpoint L P Q x y z h) (μ.prod μ) := by
  let ν := μ.prod μ
  have hs : MeasurePreserving (fun a : (G × G) × G => (a.1, a.1.2⁻¹ * (a.1.1⁻¹ * a.2)))
      (ν.prod μ) (ν.prod μ) := by
    refine (MeasurePreserving.id ν).skew_product
      (g := fun a : G × G => fun h : G => a.2⁻¹ * (a.1⁻¹ * h)) ?_ ?_
    · exact measurable_fst.snd.inv.mul (measurable_fst.fst.inv.mul measurable_snd)
    · exact ae_of_all _ fun a => by
        simpa only [mul_assoc] using map_mul_left_eq_self μ (a.2⁻¹ * a.1⁻¹)
  exact (hs.integrable_comp_of_integrable (triple_integrable μ L P Q hx hy hz)).prod_left_ae

theorem convolution_assoc_ae
    (hAssoc : ∀ g k r x y z, Q.action (g * k, r) (P.action (g, k) x y) z =
      S.action (g, k * r) x (R.action (k, r) y z))
    {x : G → V₁} {y : G → V₂} {z : G → V₃}
    (hx : Integrable x μ) (hy : Integrable y μ) (hz : Integrable z μ) :
    haarWeightedBilinear μ L Q.eval (haarWeightedBilinear μ L P.eval x y) z =ᵐ[μ]
      haarWeightedBilinear μ L S.eval x (haarWeightedBilinear μ L R.eval y z) := by
  have hR := (R.integral_estimate μ L hy hz).1.prod_left_ae
  have hR' := (measurePreserving_prod_inv_mul_swap μ μ).quasiMeasurePreserving.ae
    (quasiMeasurePreserving_snd.ae hR)
  filter_upwards [tripleEndpoint_integrable_ae μ L P Q hx hy hz, ae_ae_of_ae_prod hR'] with h hh hr
  let T (a : G × G) := tripleEndpoint L P Q x y z h (a.1, a.1⁻¹ * a.2)
  have hT : Integrable T (μ.prod μ) := (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable hh
  calc
    _ = ∫ u, ∫ g, T (g, u) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [(P.integral_estimate μ L hx hy).1.prod_left_ae] with u hu
      let D : W₁ →L[𝕜] Z := haarWeightRatio L u (u⁻¹ * h) • (Q.action (u, u⁻¹ * h)).flip (z (u⁻¹ * h))
      change D (∫ g, haarWeightedPairKernel L P.eval x y (g, u) ∂μ) = _
      rw [← D.integral_comp_comm hu]
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      have he : (g⁻¹ * u)⁻¹ * (g⁻¹ * h) = u⁻¹ * h := by simp [mul_assoc]
      simp only [T, tripleEndpoint, triple, D, haarWeightedPairKernel, eval, _root_.smul_apply,
        flip_apply, mul_inv_cancel_left, he, map_smul_of_tower, smul_smul, mul_comm]
    _ = ∫ g, ∫ u, T (g, u) ∂μ ∂μ := (integral_integral_swap hT).symm
    _ = ∫ g, ∫ k, tripleEndpoint L P Q x y z h (g, k) ∂μ ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      exact (integral_mul_left_eq_self (fun u => T (g, u)) g).symm.trans
        (integral_congr_ae (ae_of_all _ fun k => by simp [T]))
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hr] with g hg
      let D : W₂ →L[𝕜] Z := haarWeightRatio L g (g⁻¹ * h) • S.action (g, g⁻¹ * h) (x g)
      change _ = D (∫ k, haarWeightedPairKernel L R.eval y z (k, g⁻¹ * h) ∂μ)
      rw [← D.integral_comp_comm hg]
      apply integral_congr_ae (ae_of_all _ fun k => ?_)
      simp only [tripleEndpoint, triple, haarWeightedPairKernel, D, eval, _root_.smul_apply,
        map_smul_of_tower, smul_smul, hAssoc, haarWeightRatio_cocycle, mul_inv_cancel_left, mul_comm]

theorem convolution_assoc
    (hAssoc : ∀ g k r x y z, Q.action (g * k, r) (P.action (g, k) x y) z =
      S.action (g, k * r) x (R.action (k, r) y z))
    (x : Lp V₁ 1 μ) (y : Lp V₂ 1 μ) (z : Lp V₃ 1 μ) :
    Q.convolution μ L (P.convolution μ L x y) z = S.convolution μ L x (R.convolution μ L y z) := by
  apply Lp.ext
  exact (Q.convolution_ae μ L _ _).trans
    ((haarWeightedBilinear_congr μ L Q.eval (P.convolution_ae μ L x y) EventuallyEq.rfl).trans
      ((convolution_assoc_ae μ L P Q R S hAssoc (L1.integrable_coeFn x) (L1.integrable_coeFn y)
        (L1.integrable_coeFn z)).trans
        (((S.convolution_ae μ L _ _).trans
          (haarWeightedBilinear_congr μ L S.eval EventuallyEq.rfl (R.convolution_ae μ L y z))).symm)))

end HaarBilinearKernel
end Bost.LocallyCompact
