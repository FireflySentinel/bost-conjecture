module

public import Bost.LocallyCompact.HaarBanachPair
public import Bost.LocallyCompact.HaarWeightedRepresentation

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic

namespace Bost.LocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem haarWeightRatio_add (M L : ContinuousLength G) (g k : G) :
    haarWeightRatio (M.add L) g k = haarWeightRatio M g k * haarWeightRatio L g k := by
  unfold haarWeightRatio
  rw [ContinuousLength.weight_add, ContinuousLength.weight_add, ContinuousLength.weight_add]
  simp only [ContinuousLength.weight]
  field_simp

namespace WeightedCovariantRepresentation

variable {𝕜 A V : Type*} [RCLike 𝕜] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
    {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {L : ContinuousLength G}
    (P : WeightedCovariantRepresentation α L V) (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

def haarActionKernel : HaarBilinearKernel G 𝕜 A V V where
  action z := (L.weight z.1)⁻¹ • ((ContinuousLinearMap.compL 𝕜 V V V).flip
    (P.action.action z.1).toContinuousLinearMap).comp P.representationCLM
  continuous_eval := by
    have hW : Continuous (fun g : G => (L.weight g)⁻¹) :=
      (Real.continuous_exp.comp L.continuous_toFun).inv₀ fun g => (Real.exp_pos (L g)).ne'
    exact (hW.comp continuous_fst.fst).smul (P.continuous_homogeneous.comp
      (continuous_fst.fst.prodMk continuous_snd))
  bound := 1
  bound_nonneg := zero_le_one
  norm_action_le g k a x := by
    change ‖(L.weight g)⁻¹ • P.homogeneous g a x‖ ≤ 1 * (‖a‖ * ‖x‖)
    have hpos : 0 < L.weight g := Real.exp_pos _
    rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    have he : ‖P.homogeneous g a x‖ ≤ ‖a‖ * (L.weight g * ‖x‖) :=
      ((P.representation a).le_opNorm _).trans <|
        mul_le_mul (P.representation_bound a) (P.action.growth g x) (norm_nonneg _) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hpos.le)).trans_eq ?_
    rw [← mul_assoc ‖a‖, mul_comm ‖a‖, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

def coefficientGrowthKernel : HaarBilinearKernel G 𝕜 A A A where
  action z := haarWeightRatio L z.1 z.2 • (haarCoefficientKernel α).action z
  continuous_eval := (continuous_haarWeightRatio L |>.comp continuous_fst).smul
    (haarCoefficientKernel α).continuous_eval
  bound := 1
  bound_nonneg := zero_le_one
  norm_action_le g k x y := by
    change ‖haarWeightRatio L g k • (x * α g y)‖ ≤ 1 * (‖x‖ * ‖y‖)
    rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (haarWeightRatio_nonneg L g k)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (haarWeightRatio_le_one L g k)).trans
      (by simpa only [α.norm_apply] using norm_mul_le x (α g y))

omit [CompleteSpace A] in
theorem coefficientGrowthKernel_mul (M : ContinuousLength G)
    (a b : WeightedHaarCrossedProduct α μ (M.add L)) :
    (coefficientGrowthKernel (α := α) (L := L)).convolution μ M a b = (a * b : WeightedHaarCrossedProduct α μ (M.add L)) := by
  erw [← haarCoefficientKernel_mul α μ (M.add L) a b]
  apply Lp.ext
  have he : haarWeightedBilinear μ M (coefficientGrowthKernel (α := α) (L := L)).eval a b =ᵐ[μ]
      haarWeightedBilinear μ (M.add L) (haarCoefficientKernel α).eval a b := by
    apply ae_of_all
    intro h
    apply integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [haarWeightedPairKernel, HaarBilinearKernel.eval, coefficientGrowthKernel,
      _root_.smul_apply, haarWeightRatio_add, smul_smul]
  refine ((coefficientGrowthKernel (α := α) (L := L)).convolution_ae μ M a b).trans
    (he.trans ((haarCoefficientKernel α).convolution_ae μ (M.add L) a b).symm)

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [CompleteSpace V] in
theorem haarActionKernel_assoc (g k r : G) (a b : A) (x : V) :
    P.haarActionKernel.action (g, k * r) a (P.haarActionKernel.action (k, r) b x) =
      P.haarActionKernel.action (g * k, r) ((coefficientGrowthKernel (α := α) (L := L)).action (g,k) a b) x := by
  change (L.weight g)⁻¹ • P.homogeneous g a ((L.weight k)⁻¹ • P.homogeneous k b x) =
    (L.weight (g * k))⁻¹ • P.homogeneous (g * k) (haarWeightRatio L g k • (a * α g b)) x
  have h (s : ℝ) (a : A) (g : G) (x : V) : P.homogeneous g (s • a) x = s • P.homogeneous g a x := by
    change P.representationCLM (s • a) (P.action.action g x) = s • P.representationCLM a (P.action.action g x)
    rw [map_smul_of_tower, _root_.smul_apply]
  rw [map_smul_of_tower, P.homogeneous_mul_apply, h, smul_smul, smul_smul]
  congr 1
  simp only [haarWeightRatio, ContinuousLength.weight]
  field_simp

def haarDescentRepresentation (M : ContinuousLength G) :
    WeightedHaarCrossedProduct α μ (M.add L) →ₙₐ[𝕜] (Lp V 1 μ →L[𝕜] Lp V 1 μ) where
  toFun := P.haarActionKernel.convolution μ M
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro x
    change P.haarActionKernel.convolution μ M (a * b : WeightedHaarCrossedProduct α μ (M.add L)) x =
      P.haarActionKernel.convolution μ M a (P.haarActionKernel.convolution μ M b x)
    erw [← coefficientGrowthKernel_mul μ M a b]
    exact HaarBilinearKernel.convolution_assoc μ M _ _ _ _ (fun g k r a b x =>
      (P.haarActionKernel_assoc g k r a b x).symm) a b x

theorem haarDescentRepresentation_norm_le (M : ContinuousLength G)
    (a : WeightedHaarCrossedProduct α μ (M.add L)) : ‖P.haarDescentRepresentation μ M a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖P.haarActionKernel.convolution μ M (show Lp A 1 μ from a) x‖ ≤ ‖(show Lp A 1 μ from a)‖ * ‖x‖
  simpa only [haarActionKernel, one_mul] using P.haarActionKernel.convolution_norm_le μ M a x

end WeightedCovariantRepresentation
end Bost.LocallyCompact
