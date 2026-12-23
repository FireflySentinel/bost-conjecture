module

public import Bost.LocallyCompact.HaarDescentModule

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NonUnitalNormedRing B]
    [NormedSpace 𝕜 B] [NormedSpace ℝ B] [CompleteSpace B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    {β : IsometricAction 𝕜 G B} [β.StronglyContinuous] (E : EquivariantHilbertModule β)
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

private def rightTripleProduct (x : G → E.hilbert.V) (b c : G → B) (z : (G × G) × G) : E.hilbert.V :=
  E.hilbert.right (β z.1.1 (productKernel β b c (z.1.2, z.2))) (x z.1.1)

omit [NormedSpace ℝ B] [CompleteSpace B] [StarModule 𝕜 B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ 𝕜 E.hilbert.V] [μ.IsMulLeftInvariant] [SFinite μ] in
private theorem integrable_rightTripleProduct {x : G → E.hilbert.V} {b c : G → B}
    (hx : Integrable x μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    Integrable (E.rightTripleProduct x b c) ((μ.prod μ).prod μ) := by
  let ν := (μ.prod μ).prod μ
  have hfst := quasiMeasurePreserving_fst (μ := μ.prod μ) (ν := μ)
  have hg : AEStronglyMeasurable (fun z : (G × G) × G => z.1.1) ν :=
    (measurable_fst.comp measurable_fst).aestronglyMeasurable
  have ht : AEStronglyMeasurable (fun z : (G × G) × G => z.1.2) ν :=
    (measurable_snd.comp measurable_fst).aestronglyMeasurable
  have hx' : AEStronglyMeasurable (fun z : (G × G) × G => x z.1.1) ν :=
    (hx.1.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).comp_quasiMeasurePreserving hfst
  have hb' : AEStronglyMeasurable (fun z : (G × G) × G => b z.1.2) ν :=
    (hb.1.comp_quasiMeasurePreserving quasiMeasurePreserving_snd).comp_quasiMeasurePreserving hfst
  have hc' : AEStronglyMeasurable (fun z : (G × G) × G => c z.2) ν :=
    hc.1.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
  have hp := hb'.mul (β.continuous_uncurry.comp_aestronglyMeasurable (ht.prodMk hc'))
  have h : Continuous fun z : B × E.hilbert.V => E.hilbert.right z.1 z.2 :=
    (E.hilbert.right.continuous.comp continuous_fst).clm_apply continuous_snd
  have hm : AEStronglyMeasurable (E.rightTripleProduct x b c) ν :=
    h.comp_aestronglyMeasurable ((β.continuous_uncurry.comp_aestronglyMeasurable (hg.prodMk hp)).prodMk hx')
  refine ((hx.norm.mul_prod hb.norm).mul_prod hc.norm).mono' hm (ae_of_all _ fun z => ?_)
  dsimp only [rightTripleProduct, productKernel]
  calc
    _ ≤ ‖b z.1.2 * β z.1.2 (c z.2)‖ * ‖x z.1.1‖ := by
      simpa only [β.norm_apply] using E.hilbert.right_bound (β z.1.1 (b z.1.2 * β z.1.2 (c z.2))) (x z.1.1)
    _ ≤ (‖b z.1.2‖ * ‖c z.2‖) * ‖x z.1.1‖ := mul_le_mul_of_nonneg_right
      (by simpa only [β.norm_apply] using norm_mul_le (b z.1.2) (β z.1.2 (c z.2))) (norm_nonneg _)
    _ = (‖x z.1.1‖ * ‖b z.1.2‖) * ‖c z.2‖ := by ac_rfl

private def rightTripleKernel (x : G → E.hilbert.V) (b c : G → B) (h : G) (z : G × G) : E.hilbert.V :=
  E.rightTripleProduct x b c (z, z.2⁻¹ * (z.1⁻¹ * h))

omit [NormedSpace ℝ B] [CompleteSpace B] [StarModule 𝕜 B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ 𝕜 E.hilbert.V] in
private theorem integrable_rightTripleKernel_ae {x : G → E.hilbert.V} {b c : G → B}
    (hx : Integrable x μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    ∀ᵐ h ∂μ, Integrable (E.rightTripleKernel x b c h) (μ.prod μ) := by
  let ν := μ.prod μ
  have hs : MeasurePreserving
      (fun z : (G × G) × G => (z.1, z.1.2⁻¹ * (z.1.1⁻¹ * z.2))) (ν.prod μ) (ν.prod μ) := by
    refine (MeasurePreserving.id ν).skew_product
      (g := fun z : G × G => fun h : G => z.2⁻¹ * (z.1⁻¹ * h)) ?_ ?_
    · exact measurable_fst.snd.inv.mul (measurable_fst.fst.inv.mul measurable_snd)
    · exact ae_of_all _ fun z => by
        simpa only [mul_assoc] using map_mul_left_eq_self μ (z.2⁻¹ * z.1⁻¹)
  exact (hs.integrable_comp_of_integrable (E.integrable_rightTripleProduct μ hx hb hc)).prod_left_ae

omit [StarModule 𝕜 B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarRight_assoc {x : G → E.hilbert.V} {b c : G → B}
    (hx : Integrable x μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    E.haarRight μ (E.haarRight μ x b) c =ᵐ[μ] E.haarRight μ x (twistedConvolution β μ b c) := by
  have hbc : ∀ᵐ y ∂μ, Integrable (fun t => convolutionKernel β b c (t,y)) μ :=
    (integrable_convolutionKernel β μ hb hc).prod_left_ae
  have hbcPair : ∀ᵐ z : G × G ∂μ.prod μ,
      Integrable (fun t => convolutionKernel β b c (t,z.2⁻¹ * z.1)) μ :=
    (measurePreserving_prod_inv_mul_swap μ μ).quasiMeasurePreserving.ae
      (quasiMeasurePreserving_snd.ae hbc)
  filter_upwards [E.integrable_rightTripleKernel_ae μ hx hb hc, ae_ae_of_ae_prod hbcPair] with h hT hbc'
  let Q : G × G → E.hilbert.V := fun z => E.rightTripleKernel x b c h (z.1, z.1⁻¹ * z.2)
  have hQ : Integrable Q (μ.prod μ) :=
    (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable hT
  calc
    E.haarRight μ (E.haarRight μ x b) c h = ∫ u, ∫ g, Q (g,u) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [(E.integrable_haarRightKernel μ hx hb).prod_left_ae] with u hu
      change E.hilbert.right (β u (c (u⁻¹ * h))) (∫ g, E.haarRightKernel x b (g,u) ∂μ) =
        ∫ g, Q (g,u) ∂μ
      rw [← (E.hilbert.right (β u (c (u⁻¹ * h)))).integral_comp_comm hu]
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      dsimp only [Q, rightTripleKernel, rightTripleProduct, productKernel, haarRightKernel, haarRightProductKernel]
      have hgu : (g⁻¹ * u)⁻¹ * (g⁻¹ * h) = u⁻¹ * h := by simp [mul_assoc]
      rw [hgu, map_mul, ← β.mul_apply, mul_inv_cancel_left, E.hilbert.right_mul]
    _ = ∫ g, ∫ u, Q (g,u) ∂μ ∂μ := (integral_integral_swap hQ).symm
    _ = ∫ g, ∫ t, E.rightTripleKernel x b c h (g,t) ∂μ ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      exact integral_mul_left_eq_self (fun u => Q (g,u)) g |>.symm.trans
        (integral_congr_ae (ae_of_all _ fun t => by simp [Q]))
    _ = E.haarRight μ x (twistedConvolution β μ b c) h := by
      apply integral_congr_ae
      filter_upwards [hbc'] with g hg
      let T : B →L[𝕜] E.hilbert.V := (E.hilbert.right.flip (x g)).comp (β.toContinuousLinearMap g)
      change (∫ t, T (convolutionKernel β b c (t,g⁻¹ * h)) ∂μ) =
        T (∫ t, convolutionKernel β b c (t,g⁻¹ * h) ∂μ)
      exact T.integral_comp_comm hg

omit [StarModule 𝕜 B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarL1Right_assoc (x : Lp E.hilbert.V 1 μ) (b c : HaarCrossedProduct β μ) :
    E.haarL1Right μ (E.haarL1Right μ x b) c = E.haarL1Right μ x (b * c) := by
  apply Lp.ext
  calc
    (E.haarL1Right μ (E.haarL1Right μ x b) c : G → E.hilbert.V) =ᵐ[μ]
        E.haarRight μ (E.haarRight μ x b) c :=
      (E.haarL1Right_ae μ _ _).trans (E.haarRight_congr μ (E.haarL1Right_ae μ x b) EventuallyEq.rfl)
    _ =ᵐ[μ] E.haarRight μ x (twistedConvolution β μ b c) :=
      E.haarRight_assoc μ (L1.integrable_coeFn x) b.integrable c.integrable
    _ =ᵐ[μ] (E.haarL1Right μ x (b * c) : G → E.hilbert.V) :=
      ((E.haarL1Right_ae μ _ _).trans (E.haarRight_congr μ EventuallyEq.rfl (HaarCrossedProduct.coe_mul b c))).symm

omit [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
omit [NormedSpace ℝ B] [CompleteSpace B] [StarModule 𝕜 B] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarRight_add_vec {x y : G → E.hilbert.V} {b : G → B}
    (hx : Integrable x μ) (hy : Integrable y μ) (hb : Integrable b μ) :
    E.haarRight μ (x + y) b =ᵐ[μ] E.haarRight μ x b + E.haarRight μ y b := by
  filter_upwards [(E.integrable_haarRightKernel μ hx hb).prod_left_ae,
    (E.integrable_haarRightKernel μ hy hb).prod_left_ae] with h hx' hy'
  simp only [haarRight, haarRightKernel, haarRightProductKernel, Pi.add_apply, map_add]
  exact integral_add hx' hy'

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
    [NormedSpace ℝ B] [CompleteSpace B] [StarModule 𝕜 B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [β.StronglyContinuous] [μ.IsMulLeftInvariant]
    [SFinite μ] in
theorem haarRight_smul_vec (r : 𝕜) (x : G → E.hilbert.V) (b : G → B) (h : G) :
    E.haarRight μ (r • x) b h = r • E.haarRight μ x b h := by
  simp only [haarRight, haarRightKernel, haarRightProductKernel, Pi.smul_apply, map_smul]
  exact integral_smul r _

def haarL1RightOp (b : HaarCrossedProduct β μ) : Lp E.hilbert.V 1 μ →L[𝕜] Lp E.hilbert.V 1 μ :=
  ({ toFun x := E.haarL1Right μ x b
     map_add' x y := by
       apply Lp.ext
       calc
         (E.haarL1Right μ (x+y) b : G → E.hilbert.V) =ᵐ[μ] E.haarRight μ ((x : G → E.hilbert.V) + y) b :=
           (E.haarL1Right_ae μ _ _).trans (E.haarRight_congr μ (Lp.coeFn_add x y) EventuallyEq.rfl)
         _ =ᵐ[μ] E.haarRight μ x b + E.haarRight μ y b :=
           E.haarRight_add_vec μ (L1.integrable_coeFn x) (L1.integrable_coeFn y) b.integrable
         _ =ᵐ[μ] (E.haarL1Right μ x b + E.haarL1Right μ y b : Lp E.hilbert.V 1 μ) :=
           ((Lp.coeFn_add _ _).trans ((E.haarL1Right_ae μ x b).add (E.haarL1Right_ae μ y b))).symm
     map_smul' r x := by
       apply Lp.ext
       calc
         (E.haarL1Right μ (r • x) b : G → E.hilbert.V) =ᵐ[μ] E.haarRight μ (r • (x : G → E.hilbert.V)) b :=
           (E.haarL1Right_ae μ _ _).trans (E.haarRight_congr μ (Lp.coeFn_smul r x) EventuallyEq.rfl)
         _ =ᵐ[μ] r • E.haarRight μ x b := ae_of_all _ (E.haarRight_smul_vec μ r x b)
         _ =ᵐ[μ] (r • E.haarL1Right μ x b : Lp E.hilbert.V 1 μ) :=
           ((Lp.coeFn_smul r _).trans ((E.haarL1Right_ae μ x b).const_smul r)).symm } :
    Lp E.hilbert.V 1 μ →ₗ[𝕜] Lp E.hilbert.V 1 μ).mkContinuous ‖b‖ (fun x =>
      (E.norm_haarL1Right_le μ x b).trans_eq (mul_comm _ _))

omit [StarModule 𝕜 B] in
omit [IsScalarTower ℝ 𝕜 B] in
@[simp] theorem haarL1RightOp_apply (b : HaarCrossedProduct β μ) (x : Lp E.hilbert.V 1 μ) :
    E.haarL1RightOp μ b x = E.haarL1Right μ x b := rfl

end Bost.Analytic.EquivariantHilbertModule
