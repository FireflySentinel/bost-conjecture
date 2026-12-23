module

public import Bost.LocallyCompact.HaarDescentAction
public import Bost.LocallyCompact.HaarInvolution

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal NNReal

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B] [StarRing B] [CStarRing B]
    [StarModule ℝ B] [StarModule 𝕜 B]
    {β : IsometricAction 𝕜 G B} [β.StronglyContinuous] [β.PreservesStar] (E : EquivariantHilbertModule β)
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

private def starCLM : B →L[ℝ] B where
  toFun := star
  map_add' := star_add
  map_smul' r b := by simp
  cont := continuous_star

omit [SecondCountableTopology G] [T2Space G] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [CompleteSpace B] [StarRing B] [CStarRing B] [StarModule ℝ B] [SFinite μ] in
private theorem integral_mul_right_haar (q : G → B) (h : G) :
    (∫ g, q (g * h) ∂μ) = (modularCharacter h : ℝ) • ∫ g, q g ∂μ := by
  calc
    (∫ g, q (g * h) ∂μ) = ∫ g, q g ∂(μ.map fun g => g * h) :=
      ((MeasurableEquiv.mulRight h).measurableEmbedding.integral_map (μ := μ) q).symm
    _ = _ := by
      rw [map_right_mul_eq_modularCharacterFun_smul, integral_smul_nnreal_measure]
      rfl

omit [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarPairing_star {x y : G → E.hilbert.V} (hx : Integrable x μ) (hy : Integrable y μ) :
    starRepresentative β (E.haarPairing μ x y) =ᵐ[μ] E.haarPairing μ y x := by
  filter_upwards [(quasiMeasurePreserving_inv_haar μ).ae
    (E.integrable_haarPairingKernel μ hx hy).prod_left_ae] with h hh
  let L : B →L[ℝ] B := (modularCharacter h : ℝ) • ((β.toContinuousLinearMap h).restrictScalars ℝ).comp starCLM
  change L (∫ t, E.haarPairingKernel x y (t,h⁻¹) ∂μ) = ∫ t, E.haarPairingKernel y x (t,h) ∂μ
  rw [← L.integral_comp_comm hh]
  let Q (t : G) := E.haarPairingKernel y x (t,h)
  calc
    _ = ∫ t, (modularCharacter h : ℝ) • Q (t * h⁻¹) ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun t => ?_)
      change (modularCharacter h : ℝ) • β h (star (β t⁻¹ (E.hilbert.inner (x t) (y (t * h⁻¹))))) =
        (modularCharacter h : ℝ) • β (t * h⁻¹)⁻¹ (E.hilbert.inner (y (t * h⁻¹)) (x ((t * h⁻¹) * h)))
      rw [← IsometricAction.PreservesStar.map_star, E.hilbert.inner_star, ← β.mul_apply,
        mul_inv_rev, inv_inv, inv_mul_cancel_right]
    _ = ∫ t, Q t ∂μ := by
      have hd : (modularCharacter h : ℝ) * (modularCharacter h⁻¹ : ℝ) = 1 := by
        rw [← NNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, NNReal.coe_one]
      rw [integral_smul, integral_mul_right_haar μ Q, smul_smul, hd, one_smul]

omit [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarL1Pairing_star (x y : Lp E.hilbert.V 1 μ) :
    star (E.haarL1Pairing μ x y) = E.haarL1Pairing μ y x := by
  apply HaarCrossedProduct.ext
  calc
    (star (E.haarL1Pairing μ x y) : HaarCrossedProduct β μ) =ᵐ[μ] starRepresentative β (E.haarPairing μ x y) :=
      (HaarCrossedProduct.coe_star β μ _).trans (starRepresentative_congr β μ (E.haarL1Pairing_ae μ x y))
    _ =ᵐ[μ] E.haarPairing μ y x := E.haarPairing_star μ (L1.integrable_coeFn x) (L1.integrable_coeFn y)
    _ =ᵐ[μ] E.haarL1Pairing μ y x := (E.haarL1Pairing_ae μ y x).symm

private def pairingRightProduct (x y : G → E.hilbert.V) (b : G → B) (z : (G × G) × G) : B :=
  β z.1.1⁻¹ (E.hilbert.inner (x z.1.1) (E.haarRightProductKernel y b (z.1.2,z.2)))

omit [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [CompleteSpace B] [StarModule ℝ B] [β.PreservesStar] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ 𝕜 E.hilbert.V] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
private theorem integrable_pairingRightProduct {x y : G → E.hilbert.V} {b : G → B}
    (hx : Integrable x μ) (hy : Integrable y μ) (hb : Integrable b μ) :
    Integrable (E.pairingRightProduct x y b) ((μ.prod μ).prod μ) := by
  let ν := (μ.prod μ).prod μ
  have hfst := quasiMeasurePreserving_fst (μ := μ.prod μ) (ν := μ)
  have hg : AEStronglyMeasurable (fun z : (G × G) × G => z.1.1⁻¹) ν :=
    (measurable_fst.comp measurable_fst).inv.aestronglyMeasurable
  have hx' : AEStronglyMeasurable (fun z : (G × G) × G => x z.1.1) ν :=
    (hx.1.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).comp_quasiMeasurePreserving hfst
  have ht : AEStronglyMeasurable (fun z : (G × G) × G => z.1.2) ν :=
    (measurable_snd.comp measurable_fst).aestronglyMeasurable
  have hy' : AEStronglyMeasurable (fun z : (G × G) × G => y z.1.2) ν :=
    (hy.1.comp_quasiMeasurePreserving quasiMeasurePreserving_snd).comp_quasiMeasurePreserving hfst
  have hb' : AEStronglyMeasurable (fun z : (G × G) × G => b z.2) ν :=
    hb.1.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
  have hright : Continuous fun z : B × E.hilbert.V => E.hilbert.right z.1 z.2 :=
    (E.hilbert.right.continuous.comp continuous_fst).clm_apply continuous_snd
  have hr := hright.comp_aestronglyMeasurable ((β.continuous_uncurry.comp_aestronglyMeasurable
    (ht.prodMk hb')).prodMk hy')
  have hm : AEStronglyMeasurable (E.pairingRightProduct x y b) ν :=
    β.continuous_uncurry.comp_aestronglyMeasurable (hg.prodMk (E.hilbert.continuous_pairing.comp_aestronglyMeasurable
      (hx'.prodMk hr)))
  refine ((hx.norm.mul_prod hy.norm).mul_prod hb.norm).mono' hm (ae_of_all _ fun z => ?_)
  dsimp only [pairingRightProduct, haarRightProductKernel]
  rw [β.norm_apply]
  have hr := (E.hilbert.right_bound (β z.1.2 (b z.2)) (y z.1.2)).trans_eq
    (congrArg (· * ‖y z.1.2‖) (β.norm_apply _ _))
  calc
    _ ≤ ‖x z.1.1‖ * (‖b z.2‖ * ‖y z.1.2‖) :=
      (E.hilbert.inner_bound _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
    _ = (‖x z.1.1‖ * ‖y z.1.2‖) * ‖b z.2‖ := by rw [mul_comm ‖b z.2‖, ← mul_assoc]

private def pairingRightKernel (x y : G → E.hilbert.V) (b : G → B) (h : G) (z : G × G) : B :=
  E.pairingRightProduct x y b (z, z.2⁻¹ * (z.1 * h))

omit [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [CompleteSpace B] [StarModule ℝ B] [β.PreservesStar] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ 𝕜 E.hilbert.V] [μ.InnerRegular] in
private theorem integrable_pairingRightKernel_ae {x y : G → E.hilbert.V} {b : G → B}
    (hx : Integrable x μ) (hy : Integrable y μ) (hb : Integrable b μ) :
    ∀ᵐ h ∂μ, Integrable (E.pairingRightKernel x y b h) (μ.prod μ) := by
  let ν := μ.prod μ
  have hs : MeasurePreserving
      (fun z : (G × G) × G => (z.1, z.1.2⁻¹ * (z.1.1 * z.2))) (ν.prod μ) (ν.prod μ) := by
    refine (MeasurePreserving.id ν).skew_product
      (g := fun z : G × G => fun h : G => z.2⁻¹ * (z.1 * h)) ?_ ?_
    · exact measurable_fst.snd.inv.mul (measurable_fst.fst.mul measurable_snd)
    · exact ae_of_all _ fun z => by
        simpa only [mul_assoc] using map_mul_left_eq_self μ (z.2⁻¹ * z.1)
  exact (hs.integrable_comp_of_integrable (E.integrable_pairingRightProduct μ hx hy hb)).prod_left_ae

omit [IsScalarTower ℝ 𝕜 B] [StarModule ℝ B] [β.PreservesStar] [IsScalarTower ℝ 𝕜 E.hilbert.V] [μ.InnerRegular] in
theorem haarPairing_right {x y : G → E.hilbert.V} {b : G → B}
    (hx : Integrable x μ) (hy : Integrable y μ) (hb : Integrable b μ) :
    E.haarPairing μ x (E.haarRight μ y b) =ᵐ[μ] twistedConvolution β μ (E.haarPairing μ x y) b := by
  have hyb : ∀ᵐ h ∂μ, Integrable (fun t => E.haarRightKernel y b (t,h)) μ :=
    (E.integrable_haarRightKernel μ hy hb).prod_left_ae
  have hp : ∀ᵐ z : G × G ∂μ.prod μ, Integrable (fun t => E.haarRightKernel y b (t,z.2 * z.1)) μ :=
    measurePreserving_swap.quasiMeasurePreserving.ae
      ((measurePreserving_prod_mul μ μ).quasiMeasurePreserving.ae (quasiMeasurePreserving_snd.ae hyb))
  filter_upwards [E.integrable_pairingRightKernel_ae μ hx hy hb, ae_ae_of_ae_prod hp] with h hk hg
  let Q : G × G → B := fun z => E.pairingRightKernel x y b h (z.1, z.1 * z.2)
  have hQ : Integrable Q (μ.prod μ) := (measurePreserving_prod_mul μ μ).integrable_comp_of_integrable hk
  calc
    _ = ∫ g, ∫ t, E.pairingRightKernel x y b h (g,t) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hg] with g hgt
      let T := (β.toContinuousLinearMap g⁻¹).comp (E.hilbert.innerCLM (x g))
      change T (∫ t, E.haarRightKernel y b (t,g*h) ∂μ) = ∫ t, T (E.haarRightKernel y b (t,g*h)) ∂μ
      exact (T.integral_comp_comm hgt).symm
    _ = ∫ g, ∫ u, Q (g,u) ∂μ ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      exact (integral_mul_left_eq_self (fun t => E.pairingRightKernel x y b h (g,t)) g).symm
    _ = ∫ u, ∫ g, Q (g,u) ∂μ ∂μ := integral_integral_swap hQ
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(E.integrable_haarPairingKernel μ hx hy).prod_left_ae] with u hu
      change (∫ g, Q (g,u) ∂μ) = (∫ g, E.haarPairingKernel x y (g,u) ∂μ) * β u (b (u⁻¹*h))
      rw [← integral_mul_const_of_integrable hu]
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      dsimp only [Q, pairingRightKernel, pairingRightProduct, haarRightProductKernel, haarPairingKernel,
        haarPairingProductKernel]
      have hgu : (g * u)⁻¹ * (g * h) = u⁻¹ * h := by simp [mul_inv_rev, mul_assoc]
      rw [hgu, E.hilbert.inner_right, map_mul, ← β.mul_apply, inv_mul_cancel_left]

omit [IsScalarTower ℝ 𝕜 B] [StarModule ℝ B] [β.PreservesStar] [IsScalarTower ℝ 𝕜 E.hilbert.V] [μ.InnerRegular] in
theorem haarL1Pairing_right (x y : Lp E.hilbert.V 1 μ) (b : HaarCrossedProduct β μ) :
    E.haarL1Pairing μ x (E.haarL1Right μ y b) = E.haarL1Pairing μ x y * b := by
  apply HaarCrossedProduct.ext
  calc
    E.haarL1Pairing μ x (E.haarL1Right μ y b) =ᵐ[μ] E.haarPairing μ x (E.haarRight μ y b) :=
      (E.haarL1Pairing_ae μ _ _).trans (E.haarPairing_congr μ EventuallyEq.rfl (E.haarL1Right_ae μ y b))
    _ =ᵐ[μ] twistedConvolution β μ (E.haarPairing μ x y) b :=
      E.haarPairing_right μ (L1.integrable_coeFn x) (L1.integrable_coeFn y) b.integrable
    _ =ᵐ[μ] (E.haarL1Pairing μ x y * b : HaarCrossedProduct β μ) :=
      ((HaarCrossedProduct.coe_mul _ _).trans
        (twistedConvolution_congr β μ (E.haarL1Pairing_ae μ x y) EventuallyEq.rfl)).symm

end Bost.Analytic.EquivariantHilbertModule
