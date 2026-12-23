module

public import Bost.LocallyCompact.HaarPairAssociativity

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic

namespace Bost.LocallyCompact

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    (β : IsometricAction 𝕜 G B) [β.StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (L : ContinuousLength G)

def haarCoefficientKernel : HaarBilinearKernel G 𝕜 B B B where
  action z := ((ContinuousLinearMap.compL 𝕜 B B B).flip (β.toContinuousLinearMap z.1)).comp
    (ContinuousLinearMap.mul 𝕜 B)
  continuous_eval := continuous_snd.fst.mul (β.continuous_uncurry.comp (continuous_fst.fst.prodMk continuous_snd.snd))
  bound := 1
  bound_nonneg := zero_le_one
  norm_action_le g _ x y := by
    change ‖x * β g y‖ ≤ 1 * (‖x‖ * ‖y‖)
    simpa only [one_mul, β.norm_apply] using norm_mul_le x (β g y)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [CompleteSpace B] [μ.IsMulLeftInvariant] [SFinite μ] in
private theorem integral_weightedMul (a b : WeightedHaarCrossedProduct β μ L) (h : G) :
    weightedRepresentative L (twistedConvolution β μ (WeightedHaarCrossedProduct.unweight L a)
      (WeightedHaarCrossedProduct.unweight L b)) h =
    haarWeightedBilinear μ L (haarCoefficientKernel β).eval a b h := by
  unfold weightedRepresentative haarWeightedBilinear twistedConvolution
  rw [← integral_smul]
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  change L.weight h • ((L.weight g)⁻¹ • a g * β g ((L.weight (g⁻¹ * h))⁻¹ • b (g⁻¹ * h))) =
    haarWeightRatio L g (g⁻¹ * h) • (a g * β g (b (g⁻¹ * h)))
  have he (s : ℝ) (v : B) : β g (s • v) = s • β g v :=
    LinearMapClass.map_smul_of_tower (β.toContinuousLinearMap g) s v
  rw [he]
  simp only [haarWeightRatio, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel_left]
  congr 1
  simp only [ContinuousLength.weight]
  field_simp

omit [CompleteSpace B] in
theorem haarCoefficientKernel_mul (a b : WeightedHaarCrossedProduct β μ L) :
    (haarCoefficientKernel β).convolution μ L a b = (a * b : WeightedHaarCrossedProduct β μ L) := by
  apply Lp.ext
  exact ((haarCoefficientKernel β).convolution_ae μ L a b).trans
    (((WeightedHaarCrossedProduct.weightedMul_coe a b).trans (ae_of_all _ (integral_weightedMul β μ L a b))).symm)

variable (E : BanachPair 𝕜 B)

def haarLeftKernel : HaarBilinearKernel G 𝕜 B E.Left E.Left where
  action z := E.left.comp (β.toContinuousLinearMap (z.1 * z.2)⁻¹)
  continuous_eval := continuous_haarPairLeftProduct E
  bound := ‖E.left‖
  bound_nonneg := norm_nonneg _
  norm_action_le g k a v := by
    change ‖E.left (β (g * k)⁻¹ a) v‖ ≤ ‖E.left‖ * (‖a‖ * ‖v‖)
    calc
      _ ≤ ‖E.left (β (g * k)⁻¹ a)‖ * ‖v‖ := le_opNorm _ _
      _ ≤ (‖E.left‖ * ‖β (g * k)⁻¹ a‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
      _ = _ := by rw [β.norm_apply, mul_assoc]

def haarRightKernel : HaarBilinearKernel G 𝕜 E.Right B E.Right where
  action z := (E.right.comp (β.toContinuousLinearMap z.1)).flip
  continuous_eval := continuous_haarPairRightProduct E
  bound := ‖E.right‖
  bound_nonneg := norm_nonneg _
  norm_action_le g _ v a := by
    change ‖E.right (β g a) v‖ ≤ ‖E.right‖ * (‖v‖ * ‖a‖)
    calc
      _ ≤ ‖E.right (β g a)‖ * ‖v‖ := le_opNorm _ _
      _ ≤ (‖E.right‖ * ‖β g a‖) * ‖v‖ := mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
      _ = _ := by rw [β.norm_apply, mul_assoc, mul_comm ‖a‖]

def haarPairKernel : HaarBilinearKernel G 𝕜 E.Left E.Right B where
  action z := (ContinuousLinearMap.compL 𝕜 E.Right B B (β.toContinuousLinearMap z.1)).comp E.pairing
  continuous_eval := continuous_haarPairProduct E
  bound := 1
  bound_nonneg := zero_le_one
  norm_action_le g _ x y := by
    change ‖β g (E.pairing x y)‖ ≤ 1 * (‖x‖ * ‖y‖)
    simpa only [one_mul, β.norm_apply] using E.pairing_bound x y

variable [NormedSpace ℝ E.Left] [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Left] [IsScalarTower ℝ 𝕜 E.Right]

omit [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right] in
theorem haarLeft_mul (a b : WeightedHaarCrossedProduct β μ L) (x : Lp E.Left 1 μ) :
    (haarLeftKernel β E).convolution μ L (a * b : WeightedHaarCrossedProduct β μ L) x =
      (haarLeftKernel β E).convolution μ L a ((haarLeftKernel β E).convolution μ L b x) := by
  erw [← haarCoefficientKernel_mul β μ L a b]
  apply HaarBilinearKernel.convolution_assoc
  intro g k r a b x
  change E.left (β ((g * k) * r)⁻¹ (a * β g b)) x =
    E.left (β (g * (k * r))⁻¹ a) (E.left (β (k * r)⁻¹ b) x)
  have h : ((g * k) * r)⁻¹ * g = (k * r)⁻¹ := by
    rw [mul_assoc, mul_inv_rev, inv_mul_cancel_right]
  rw [map_mul, ← β.mul_apply, h, E.left_mul, mul_assoc]

omit [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left] in
theorem haarRight_mul (a b : WeightedHaarCrossedProduct β μ L) (x : Lp E.Right 1 μ) :
    (haarRightKernel β E).convolution μ L x (a * b : WeightedHaarCrossedProduct β μ L) =
      (haarRightKernel β E).convolution μ L ((haarRightKernel β E).convolution μ L x a) b := by
  erw [← haarCoefficientKernel_mul β μ L a b]
  symm
  apply HaarBilinearKernel.convolution_assoc
  intro g k r x a b
  change E.right (β (g * k) b) (E.right (β g a) x) = E.right (β g (a * β k b)) x
  rw [map_mul, ← β.mul_apply, E.right_mul]

omit [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right] in
theorem haarPair_left (a : WeightedHaarCrossedProduct β μ L) (x : Lp E.Left 1 μ) (y : Lp E.Right 1 μ) :
    (haarPairKernel β E).convolution μ L ((haarLeftKernel β E).convolution μ L a x) y =
      a * (show WeightedHaarCrossedProduct β μ L from (haarPairKernel β E).convolution μ L x y) := by
  erw [← haarCoefficientKernel_mul β μ L a (show WeightedHaarCrossedProduct β μ L from
    (haarPairKernel β E).convolution μ L x y)]
  apply HaarBilinearKernel.convolution_assoc
  intro g k r a x y
  change β (g * k) (E.pairing (E.left (β (g * k)⁻¹ a) x) y) = a * β g (β k (E.pairing x y))
  rw [E.pairing_left, map_mul, ← β.mul_apply, ← β.mul_apply, mul_inv_cancel, β.one_apply]

omit [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left] in
theorem haarPair_right (x : Lp E.Left 1 μ) (y : Lp E.Right 1 μ) (a : WeightedHaarCrossedProduct β μ L) :
    (haarPairKernel β E).convolution μ L x ((haarRightKernel β E).convolution μ L y a) =
      (show WeightedHaarCrossedProduct β μ L from (haarPairKernel β E).convolution μ L x y) * a := by
  erw [← haarCoefficientKernel_mul β μ L (show WeightedHaarCrossedProduct β μ L from
    (haarPairKernel β E).convolution μ L x y) a]
  symm
  apply HaarBilinearKernel.convolution_assoc
  intro g k r x y a
  change β g (E.pairing x y) * β (g * k) a = β g (E.pairing x (E.right (β k a) y))
  rw [E.pairing_right, map_mul, ← β.mul_apply]

def haarDescendedBanachPair : BanachPair 𝕜 (WeightedHaarCrossedProduct β μ L) where
  Left := Lp E.Left 1 μ
  Right := Lp E.Right 1 μ
  left := (haarLeftKernel β E).convolution μ L
  right := ((haarRightKernel β E).convolution μ L).flip
  pairing := (haarPairKernel β E).convolution μ L
  left_mul := haarLeft_mul β μ L E
  right_mul := haarRight_mul β μ L E
  pairing_left := haarPair_left β μ L E
  pairing_right a x y := haarPair_right β μ L E x y a
  pairing_bound x y := by
    change ‖(haarPairKernel β E).convolution μ L x y‖ ≤ _
    simpa only [haarPairKernel, one_mul] using (haarPairKernel β E).convolution_norm_le μ L x y

end Bost.LocallyCompact
