module

public import Bost.LocallyCompact.HaarBanachPair

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic

namespace Bost.Analytic.BanachPair

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

abbrev regular (𝕜 B : Type*) [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] : BanachPair 𝕜 B where
  Left := B
  Right := B
  left := ContinuousLinearMap.mul 𝕜 B
  right := (ContinuousLinearMap.mul 𝕜 B).flip
  pairing := ContinuousLinearMap.mul 𝕜 B
  left_mul := mul_assoc
  right_mul a b x := (mul_assoc x a b).symm
  pairing_left a x y := mul_assoc a x y
  pairing_right a x y := (mul_assoc x y a).symm
  pairing_bound := norm_mul_le

end Bost.Analytic.BanachPair

namespace Bost.LocallyCompact

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    (β : IsometricAction 𝕜 G B) [β.StronglyContinuous] (μ : Measure G)
    [IsMulLeftInvariant μ] [SFinite μ] (L : ContinuousLength G)

omit [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [μ.IsMulLeftInvariant]
    [SFinite μ] in
theorem integrable_twist (f : G → B) (hf : Integrable f μ) : Integrable (fun g => β g (f g)) μ :=
  hf.norm.mono' (β.continuous_uncurry.comp_aestronglyMeasurable
    (measurable_id.aestronglyMeasurable.prodMk hf.1)) (ae_of_all _ fun g => (β.norm_apply g (f g)).le)

omit [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [μ.IsMulLeftInvariant]
    [SFinite μ] in
theorem integrable_untwist (f : G → B) (hf : Integrable f μ) : Integrable (fun g => β g⁻¹ (f g)) μ :=
  hf.norm.mono' (β.continuous_uncurry.comp_aestronglyMeasurable
    (measurable_id.inv.aestronglyMeasurable.prodMk hf.1)) (ae_of_all _ fun g => (β.norm_apply g⁻¹ (f g)).le)

def twistHaarFun (f : Lp B 1 μ) : Lp B 1 μ :=
  (memLp_one_iff_integrable.mpr (integrable_twist β μ f (L1.integrable_coeFn f))).toLp (fun g => β g (f g))

def untwistHaarFun (f : Lp B 1 μ) : Lp B 1 μ :=
  (memLp_one_iff_integrable.mpr (integrable_untwist β μ f (L1.integrable_coeFn f))).toLp (fun g => β g⁻¹ (f g))

omit [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem twistHaarFun_ae (f : Lp B 1 μ) : twistHaarFun β μ f =ᵐ[μ] fun g => β g (f g) := MemLp.coeFn_toLp _
omit [NormedSpace ℝ
  B] [CompleteSpace
  B] [IsScalarTower 𝕜 B
  B] [SMulCommClass 𝕜 B
  B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem untwistHaarFun_ae (f : Lp B 1 μ) : untwistHaarFun β μ f =ᵐ[μ] fun g => β g⁻¹ (f g) := MemLp.coeFn_toLp _

def haarRegularTransport : Lp B 1 μ ≃ₗᵢ[𝕜] Lp B 1 μ where
  toFun := twistHaarFun β μ
  invFun := untwistHaarFun β μ
  left_inv f := by
    apply Lp.ext
    filter_upwards [untwistHaarFun_ae β μ (twistHaarFun β μ f), twistHaarFun_ae β μ f] with g hg hf
    rw [hg, hf, ← β.mul_apply, inv_mul_cancel, β.one_apply]
  right_inv f := by
    apply Lp.ext
    filter_upwards [twistHaarFun_ae β μ (untwistHaarFun β μ f), untwistHaarFun_ae β μ f] with g hg hf
    rw [hg, hf, ← β.mul_apply, mul_inv_cancel, β.one_apply]
  map_add' x y := by
    apply Lp.ext
    filter_upwards [twistHaarFun_ae β μ (x+y), twistHaarFun_ae β μ x, twistHaarFun_ae β μ y,
      Lp.coeFn_add x y, Lp.coeFn_add (twistHaarFun β μ x) (twistHaarFun β μ y)] with g hg hx hy hxy hsum
    rw [hg, hxy, hsum, Pi.add_apply, Pi.add_apply, hx, hy, map_add]
  map_smul' r x := by
    apply Lp.ext
    filter_upwards [twistHaarFun_ae β μ (r • x), twistHaarFun_ae β μ x,
      Lp.coeFn_smul r x, Lp.coeFn_smul r (twistHaarFun β μ x)] with g hg hx hxr hsum
    change twistHaarFun β μ (r • x) g = (r • twistHaarFun β μ x) g
    rw [hg, hsum, hxr, Pi.smul_apply, Pi.smul_apply, hx, β.map_smul]
  norm_map' f := by
    change ‖twistHaarFun β μ f‖ = ‖f‖
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [twistHaarFun_ae β μ f] with g hg
    exact (congrArg norm hg).trans (β.norm_apply g (f g))

omit [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem haarRegularTransport_ae (f : Lp B 1 μ) :
    haarRegularTransport β μ f =ᵐ[μ] fun g => β g (f g) :=
  twistHaarFun_ae β μ f

theorem haarRegular_right (x a : WeightedHaarCrossedProduct β μ L) :
    (haarDescendedBanachPair β μ L (BanachPair.regular 𝕜 B)).right a x = (x * a : WeightedHaarCrossedProduct β μ L) := by
  let P := haarRightKernel β (BanachPair.regular 𝕜 B)
  let Q := haarCoefficientKernel β
  change P.convolution μ L x a = (x * a : WeightedHaarCrossedProduct β μ L)
  erw [← haarCoefficientKernel_mul β μ L x a]
  apply Lp.ext
  exact (P.convolution_ae μ L x a).trans (Q.convolution_ae μ L x a).symm

theorem haarRegular_pairing (x y : Lp B 1 μ) :
    (haarDescendedBanachPair β μ L (BanachPair.regular 𝕜 B)).pairing x y =
      (show WeightedHaarCrossedProduct β μ L from haarRegularTransport β μ x) *
        (show WeightedHaarCrossedProduct β μ L from y) := by
  let P := haarPairKernel β (BanachPair.regular 𝕜 B)
  let Q := haarCoefficientKernel β
  change P.convolution μ L x y =
    (show WeightedHaarCrossedProduct β μ L from haarRegularTransport β μ x) *
      (show WeightedHaarCrossedProduct β μ L from y)
  erw [← haarCoefficientKernel_mul β μ L]
  apply Lp.ext
  have h₁ := (P.convolution_ae μ L x y)
  have h₂ := (Q.convolution_ae μ L (haarRegularTransport β μ x) y).trans
    (haarWeightedBilinear_congr μ L Q.eval (twistHaarFun_ae β μ x) EventuallyEq.rfl)
  refine h₁.trans (.trans ?_ h₂.symm)
  apply ae_of_all
  intro h
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change haarWeightRatio L g (g⁻¹ * h) • β g (x g * y (g⁻¹ * h)) =
      haarWeightRatio L g (g⁻¹ * h) • (β g (x g) * β g (y (g⁻¹ * h)))
    rw [map_mul]

theorem haarRegular_left (a : WeightedHaarCrossedProduct β μ L) (x : Lp B 1 μ) :
    haarRegularTransport β μ ((haarDescendedBanachPair β μ L (BanachPair.regular 𝕜 B)).left a x) =
      (a * (show WeightedHaarCrossedProduct β μ L from haarRegularTransport β μ x) : WeightedHaarCrossedProduct β μ L) := by
  let P := haarLeftKernel β (BanachPair.regular 𝕜 B)
  let Q := haarCoefficientKernel β
  change haarRegularTransport β μ (P.convolution μ L a x) =
    (a * (show WeightedHaarCrossedProduct β μ L from haarRegularTransport β μ x) : WeightedHaarCrossedProduct β μ L)
  erw [← haarCoefficientKernel_mul β μ L]
  apply Lp.ext
  have h₁ := (twistHaarFun_ae β μ (P.convolution μ L a x)).trans
    ((P.convolution_ae μ L a x).mono fun g h => congrArg (β g) h)
  have h₂ := (Q.convolution_ae μ L a (haarRegularTransport β μ x)).trans
    (haarWeightedBilinear_congr μ L Q.eval EventuallyEq.rfl (twistHaarFun_ae β μ x))
  refine h₁.trans (.trans ?_ h₂.symm)
  filter_upwards [(P.integral_estimate μ L (L1.integrable_coeFn a) (L1.integrable_coeFn x)).1.prod_left_ae] with h hh
  change (β.toContinuousLinearMap h) (∫ g, haarWeightedPairKernel L P.eval a x (g,h) ∂μ) = _
  rw [← (β.toContinuousLinearMap h).integral_comp_comm hh]
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  change (β.toContinuousLinearMap h) (haarWeightRatio L g (g⁻¹ * h) • (β (g * (g⁻¹ * h))⁻¹ (a g) * x (g⁻¹ * h))) =
    haarWeightRatio L g (g⁻¹ * h) • (a g * β g (β (g⁻¹ * h) (x (g⁻¹ * h))))
  rw [mul_inv_cancel_left, map_smul_of_tower]
  apply congrArg (haarWeightRatio L g (g⁻¹ * h) • ·)
  change β h (β h⁻¹ (a g) * x (g⁻¹ * h)) = a g * β g (β (g⁻¹ * h) (x (g⁻¹ * h)))
  rw [map_mul, ← β.mul_apply, ← β.mul_apply, mul_inv_cancel, β.one_apply, mul_inv_cancel_left]

end Bost.LocallyCompact
