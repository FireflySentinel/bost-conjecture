module

public import Bost.LocallyCompact.HaarCompactOperator

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.LocallyCompact


variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

def lowerGrowth (L : ContinuousLength G) (g : G) : ℝ := (L.weight g ^ 2)⁻¹

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_lowerGrowth (L : ContinuousLength G) : Continuous (lowerGrowth L) :=
  ((Real.continuous_exp.comp L.continuous_toFun).pow 2).inv₀ fun g => (pow_pos (Real.exp_pos (L g)) 2).ne'

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem lowerGrowth_nonneg (L : ContinuousLength G) (g : G) : 0 ≤ lowerGrowth L g :=
  inv_nonneg.mpr (sq_nonneg _)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem lowerGrowth_le_one (L : ContinuousLength G) (g : G) : lowerGrowth L g ≤ 1 := by
  have h : 1 ≤ L.weight g := Real.one_le_exp_iff.mpr (L.nonneg g)
  apply inv_le_one_of_one_le₀
  simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h 2

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 V] [NormedSpace 𝕜 W] [NormedSpace 𝕜 Z]

namespace HaarBilinearKernel

variable (F : HaarBilinearKernel G 𝕜 V W Z)

def scaleKernel (c : G × G → ℝ) (hc : Continuous c) (hb : ∀ z, 0 ≤ c z ∧ c z ≤ 1) :
    HaarBilinearKernel G 𝕜 V W Z where
  action z := algebraMap ℝ 𝕜 (c z) • F.action z
  continuous_eval := ((algebraMap_isometry ℝ 𝕜).continuous.comp (hc.comp continuous_fst)).smul F.continuous_eval
  bound := F.bound
  bound_nonneg := F.bound_nonneg
  norm_action_le g k x y := by
    change ‖algebraMap ℝ 𝕜 (c (g,k)) • F.action (g,k) x y‖ ≤ _
    rw [norm_smul, (algebraMap_isometry ℝ 𝕜).norm_map_of_map_zero (map_zero _),
      Real.norm_eq_abs, abs_of_nonneg (hb (g,k)).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb (g,k)).2).trans (F.norm_action_le g k x y)

omit [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
theorem scaleKernel_apply [NormedSpace ℝ Z] [IsScalarTower ℝ 𝕜 Z] (c : G × G → ℝ)
    (hc : Continuous c) (hb : ∀ z, 0 ≤ c z ∧ c z ≤ 1) (z : G × G) (x : V) (y : W) :
    (F.scaleKernel c hc hb).action z x y = c z • F.action z x y := by
  change algebraMap ℝ 𝕜 (c z) • F.action z x y = _
  exact algebraMap_smul 𝕜 (c z) (F.action z x y)

def scaleFirst (L : ContinuousLength G) :=
  F.scaleKernel (fun z => lowerGrowth L z.1) ((continuous_lowerGrowth L).comp continuous_fst)
    (fun z => ⟨lowerGrowth_nonneg L z.1, lowerGrowth_le_one L z.1⟩)

def scaleSecond (L : ContinuousLength G) :=
  F.scaleKernel (fun z => lowerGrowth L z.2) ((continuous_lowerGrowth L).comp continuous_snd)
    (fun z => ⟨lowerGrowth_nonneg L z.2, lowerGrowth_le_one L z.2⟩)

end HaarBilinearKernel

section Lower

variable (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (L : ContinuousLength G)

omit [μ.IsMulLeftInvariant] [SFinite μ] in
omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem integrable_lowerL1 [NormedSpace ℝ V] (x : Lp V 1 μ) :
    Integrable (fun g => lowerGrowth L g • x g) μ := by
  have hx := L1.integrable_coeFn x
  refine hx.mono ((continuous_lowerGrowth L).aestronglyMeasurable.smul hx.1) (ae_of_all _ fun g => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lowerGrowth_nonneg L g)]
  exact mul_le_of_le_one_left (norm_nonneg _) (lowerGrowth_le_one L g)

def lowerGrowthL1 [NormedSpace ℝ V] (x : Lp V 1 μ) : Lp V 1 μ :=
  (memLp_one_iff_integrable.mpr (integrable_lowerL1 μ L x)).toLp (fun g => lowerGrowth L g • x g)

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
omit [μ.IsMulLeftInvariant] [SFinite μ] in
theorem lowerGrowthL1_ae [NormedSpace ℝ V] (x : Lp V 1 μ) :
    lowerGrowthL1 μ L x =ᵐ[μ] fun g => lowerGrowth L g • x g := MemLp.coeFn_toLp _

variable [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W]
    [NormedSpace ℝ Z] [IsScalarTower ℝ 𝕜 Z] [CompleteSpace Z] (M : ContinuousLength G)

omit [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] [CompleteSpace Z] in
theorem convolution_lowerGrowth_left (F : HaarBilinearKernel G 𝕜 V W Z)
    (x : Lp V 1 μ) (y : Lp W 1 μ) :
    F.convolution μ M (lowerGrowthL1 μ L x) y = (F.scaleFirst L).convolution μ M x y := by
  let H := F.scaleFirst L
  apply Lp.ext
  have ha := (F.convolution_ae μ M (lowerGrowthL1 μ L x) y).trans
    (haarWeightedBilinear_congr μ M F.eval (lowerGrowthL1_ae μ L x) EventuallyEq.rfl)
  refine ha.trans (.trans ?_ (H.convolution_ae μ M x y).symm)
  apply ae_of_all
  intro h
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [haarWeightedPairKernel, HaarBilinearKernel.eval, H, HaarBilinearKernel.scaleFirst, HaarBilinearKernel.scaleKernel,
    map_smul_of_tower, _root_.smul_apply, algebraMap_smul]

omit [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace Z] in
theorem convolution_lowerGrowth_right (F : HaarBilinearKernel G 𝕜 V W Z)
    (x : Lp V 1 μ) (y : Lp W 1 μ) :
    F.convolution μ M x (lowerGrowthL1 μ L y) = (F.scaleSecond L).convolution μ M x y := by
  let H := F.scaleSecond L
  apply Lp.ext
  have ha := (F.convolution_ae μ M x (lowerGrowthL1 μ L y)).trans
    (haarWeightedBilinear_congr μ M F.eval EventuallyEq.rfl (lowerGrowthL1_ae μ L y))
  refine ha.trans (.trans ?_ (H.convolution_ae μ M x y).symm)
  apply ae_of_all
  intro h
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [haarWeightedPairKernel, HaarBilinearKernel.eval, H, HaarBilinearKernel.scaleSecond, HaarBilinearKernel.scaleKernel,
    map_smul_of_tower, _root_.smul_apply, algebraMap_smul]

end Lower

theorem realScalarTower_restrict (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    letI := NormedSpace.restrictScalars ℝ 𝕜 Z
    IsScalarTower ℝ 𝕜 Z := by
  let := NormedSpace.restrictScalars ℝ 𝕜 Z
  constructor
  intro r c z
  change (r • c) • z = (algebraMap ℝ 𝕜 r) • (c • z)
  rw [Algebra.smul_def r c, mul_smul]

def convolutionValue [CompleteSpace Z]
    (K : HaarBilinearKernel G 𝕜 V W Z) (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (M : ContinuousLength G) (x : Lp V 1 μ) (y : Lp W 1 μ) : Lp Z 1 μ :=
  letI := NormedSpace.restrictScalars ℝ 𝕜 Z
  letI := realScalarTower_restrict (𝕜 := 𝕜) Z
  K.convolution μ M x y

private theorem convolutionValue_ae [CompleteSpace Z]
    (K : HaarBilinearKernel G 𝕜 V W Z) (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (M : ContinuousLength G) (x : Lp V 1 μ) (y : Lp W 1 μ) :
    letI := NormedSpace.restrictScalars ℝ 𝕜 Z
    convolutionValue K μ M x y =ᵐ[μ] haarWeightedBilinear μ M K.eval x y :=
  letI := NormedSpace.restrictScalars ℝ 𝕜 Z
  letI := realScalarTower_restrict (𝕜 := 𝕜) Z
  K.convolution_ae μ M x y

def normalizedRankAction (L : ContinuousLength G)
    (U : G → W ≃L[𝕜] W) (R : V →L[𝕜] W →L[𝕜] Z) (z : G × G) : V →L[𝕜] W →L[𝕜] Z :=
  algebraMap ℝ 𝕜 ((L.weight (z.1*z.2))⁻¹) • ((ContinuousLinearMap.compL 𝕜 W W Z).flip
    (U (z.1*z.2)).toContinuousLinearMap).comp R

def normalizedKernel (L : ContinuousLength G) (U : WeightedAction (𝕜 := 𝕜) L W)
    (R : V →L[𝕜] W →L[𝕜] Z) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x y, ‖R x y‖ ≤ C * ‖x‖ * ‖y‖) :
    HaarBilinearKernel G 𝕜 V W Z where
  action := normalizedRankAction L U.action R
  continuous_eval := by
    have hw : Continuous (fun g : G => (L.weight g)⁻¹) :=
      (Real.continuous_exp.comp L.continuous_toFun).inv₀ fun g => (Real.exp_pos (L g)).ne'
    have hm : Continuous (fun z : (G × G) × (V × W) => z.1.1 * z.1.2) := continuous_fst.fst.mul continuous_fst.snd
    have hu := U.continuous_apply.comp (hm.prodMk continuous_snd.snd)
    change Continuous (fun z : (G × G) × (V × W) =>
      algebraMap ℝ 𝕜 ((L.weight (z.1.1*z.1.2))⁻¹) • R z.2.1 (U.action (z.1.1*z.1.2) z.2.2))
    exact ((algebraMap_isometry ℝ 𝕜).continuous.comp (hw.comp hm)).smul
      ((R.continuous.comp continuous_snd.fst).clm_apply hu)
  bound := C
  bound_nonneg := hC
  norm_action_le g k x y := by
    let w := L.weight (g*k)
    have hw : 0 < w := Real.exp_pos _
    change ‖algebraMap ℝ 𝕜 (w⁻¹) • R x (U.action (g*k) y)‖ ≤ C * (‖x‖ * ‖y‖)
    rw [norm_smul, (algebraMap_isometry ℝ 𝕜).norm_map_of_map_zero (map_zero _),
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw.le)]
    calc
      _ ≤ w⁻¹ * (C * ‖x‖ * ‖U.action (g*k) y‖) := mul_le_mul_of_nonneg_left (hb x _) (inv_nonneg.mpr hw.le)
      _ ≤ w⁻¹ * (C * ‖x‖ * (w * ‖y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (U.growth (g*k) y) (mul_nonneg hC (norm_nonneg _)))
          (inv_nonneg.mpr hw.le)
      _ = _ := by field_simp

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    {β : IsometricAction 𝕜 G B} {L : ContinuousLength G} {E : BanachPair 𝕜 B}
    (U : WeightedBanachPairAction L E β.toMonoidHom)
    [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left]

def normalizedRankKernel : HaarBilinearKernel G 𝕜 E.Right E.Left E.compactOperators :=
  normalizedKernel L U.leftAction E.rankOneCLM (C := max ‖E.left‖ ‖E.right‖)
    ((norm_nonneg E.left).trans (le_max_left _ _)) E.norm_rankOne_le

def haarRankOneKernel : HaarBilinearKernel G 𝕜 E.Right E.Left E.compactOperators :=
  (normalizedRankKernel U).scaleKernel (fun z => haarWeightRatio L z.1 z.2 ^ 2)
    ((continuous_haarWeightRatio L).pow 2) (fun z => ⟨sq_nonneg _, by
      have h := pow_le_pow_left₀ (haarWeightRatio_nonneg L z.1 z.2) (haarWeightRatio_le_one L z.1 z.2) 2
      simpa only [one_pow] using h⟩)

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ E.Left]
    [IsScalarTower ℝ 𝕜 E.Left] in
theorem haarRankOneKernel_apply (g k : G) (x : E.Right) (y : E.Left) :
    (haarRankOneKernel U).action (g,k) x y =
      algebraMap ℝ 𝕜 (lowerGrowth L g * lowerGrowth L k * L.weight (g*k)) •
        E.rankOneCLM x (U.leftAction.action (g*k) y) := by
  change algebraMap ℝ 𝕜 (haarWeightRatio L g k ^ 2) •
    (algebraMap ℝ 𝕜 ((L.weight (g*k))⁻¹) • E.rankOneCLM x (U.leftAction.action (g*k) y)) = _
  rw [smul_smul, ← map_mul]
  congr 1
  congr 1
  simp only [haarWeightRatio, lowerGrowth, ContinuousLength.weight]
  field_simp

section RankCoefficient

variable [CompleteSpace E.compactOperators] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (M : ContinuousLength G)

local instance compactRankReal : NormedSpace ℝ ↥E.compactOperators := NormedSpace.restrictScalars ℝ 𝕜 _

def haarRankOneConvolution (x : Lp E.Right 1 μ) (y : Lp E.Left 1 μ) : Lp E.compactOperators 1 μ :=
  convolutionValue (haarRankOneKernel U) μ M x y

omit [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left] in
theorem haarRankOneConvolution_ae (x : Lp E.Right 1 μ) (y : Lp E.Left 1 μ) :
    haarRankOneConvolution U μ M x y =ᵐ[μ]
      haarWeightedBilinear μ M (haarRankOneKernel U).eval x y :=
  convolutionValue_ae (haarRankOneKernel U) μ M x y

end RankCoefficient

section Descent

variable [β.StronglyContinuous] [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right] [CompleteSpace E.compactOperators]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (M : ContinuousLength G)

omit [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ B B]
    [SMulCommClass ℝ B B] [CompleteSpace ↥E.compactOperators] in
omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem right_scalarRank_identity (g k r : G) (x : E.Right) (y : E.Left) (z : E.Right) :
    (haarCompactRightKernel U).action (g*k,r) ((haarRankOneKernel U).action (g,k) x y) z =
      lowerGrowth L g • (haarRightKernel β E).action (g,k*r) x
        (lowerGrowth L k • (haarPairKernel β E).action (k,r) y z) := by
  rw [haarCompactRightKernel_apply, haarRankOneKernel_apply]
  simp only [algebraMap_smul]
  change (L.weight (g*k))⁻¹ •
      ((lowerGrowth L g * lowerGrowth L k * L.weight (g*k)) •
        E.right (E.pairing (U.leftAction.action (g*k) y) (U.rightAction.action (g*k) z)) x) =
    lowerGrowth L g • E.right (β g (lowerGrowth L k • β k (E.pairing y z))) x
  have h (s : ℝ) (b : B) : β g (s • b) = s • β g b :=
    LinearMapClass.map_smul_of_tower (β.toContinuousLinearMap g) s b
  rw [U.pairing_compatible, h, map_smul_of_tower, _root_.smul_apply, ← β.mul_apply, smul_smul, smul_smul]
  congr 1
  simp only [ContinuousLength.weight]
  field_simp

omit [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ B B]
    [SMulCommClass ℝ B B] [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right]
    [CompleteSpace ↥E.compactOperators] in
omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem left_scalarRank_identity (g k r : G) (z : E.Left) (x : E.Right) (y : E.Left) :
    (haarCompactLeftKernel U).action (g,k*r) z ((haarRankOneKernel U).action (k,r) x y) =
      lowerGrowth L r • (haarLeftKernel β E).action (g*k,r)
        (lowerGrowth L k • (haarPairKernel β E).action (g,k) z x) y := by
  rw [haarCompactLeftKernel_apply, haarRankOneKernel_apply]
  change (L.weight (k*r))⁻¹ • U.leftAction.action (k*r)⁻¹
      ((algebraMap ℝ 𝕜 (lowerGrowth L k * lowerGrowth L r * L.weight (k*r)) •
        E.rankOneCLM x (U.leftAction.action (k*r) y)).val.1 z) =
    lowerGrowth L r • E.left (β ((g*k)*r)⁻¹ (lowerGrowth L k • β g (E.pairing z x))) y
  have hL (g : G) (s : ℝ) (v : E.Left) : U.leftAction.action g (s • v) = s • U.leftAction.action g v :=
    LinearMapClass.map_smul_of_tower (U.leftAction.action g).toContinuousLinearMap s v
  have hb (g : G) (s : ℝ) (b : B) : β g (s • b) = s • β g b :=
    LinearMapClass.map_smul_of_tower (β.toContinuousLinearMap g) s b
  have hU : U.leftAction.action (k*r)⁻¹ (U.leftAction.action (k*r) y) = y := by
    change (U.leftAction.action (k*r)⁻¹ * U.leftAction.action (k*r)) y = y
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have hg : ((g*k)*r)⁻¹ * g = (k*r)⁻¹ := by
    rw [mul_assoc, mul_inv_rev, inv_mul_cancel_right]
  rw [Submodule.coe_smul, Prod.smul_fst, _root_.smul_apply, rankOneCLM_val, BanachPair.rankOne_left, algebraMap_smul,
    hL, U.left_compatible (k*r)⁻¹, hU, hb, ← β.mul_apply, hg, map_smul_of_tower, _root_.smul_apply,
    smul_smul, smul_smul]
  congr 1
  simp only [ContinuousLength.weight]
  field_simp

theorem haarCompactConvolution_rankOne (x : Lp E.Right 1 μ) (y : Lp E.Left 1 μ) :
    haarCompactConvolution U μ M (haarRankOneConvolution U μ M x y) =
      (haarDescendedBanachPair β μ M E).rankOne (lowerGrowthL1 μ L x) (lowerGrowthL1 μ L y) := by
  let K := haarPairKernel β E
  let P := haarLeftKernel β E
  let Q := haarRightKernel β E
  let C := haarRankOneKernel U
  let : NormedSpace ℝ ↥E.compactOperators := NormedSpace.restrictScalars ℝ 𝕜 _
  let := realScalarTower_restrict (𝕜 := 𝕜) (↥E.compactOperators)
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z
  · let S := haarCompactLeftKernel U
    change S.convolution μ M z (haarRankOneConvolution U μ M x y) =
      P.convolution μ M (K.convolution μ M z (lowerGrowthL1 μ L x)) (lowerGrowthL1 μ L y)
    have ha (g k r : G) (z : E.Left) (x : E.Right) (y : E.Left) :
        (P.scaleSecond L).action (g*k,r) ((K.scaleSecond L).action (g,k) z x) y =
          S.action (g,k*r) z (C.action (k,r) x y) := by
      simpa only [HaarBilinearKernel.scaleSecond, HaarBilinearKernel.scaleKernel_apply] using
        (left_scalarRank_identity U g k r z x y).symm
    calc
      _ = (P.scaleSecond L).convolution μ M ((K.scaleSecond L).convolution μ M z x) y :=
        (HaarBilinearKernel.convolution_assoc μ M (K.scaleSecond L) (P.scaleSecond L) C S ha z x y).symm
      _ = P.convolution μ M ((K.scaleSecond L).convolution μ M z x) (lowerGrowthL1 μ L y) :=
        (convolution_lowerGrowth_right μ L M P _ y).symm
      _ = _ := congrArg (fun v => P.convolution μ M v (lowerGrowthL1 μ L y))
        (convolution_lowerGrowth_right μ L M K z x).symm
  · let S := haarCompactRightKernel U
    change S.convolution μ M (haarRankOneConvolution U μ M x y) z =
      Q.convolution μ M (lowerGrowthL1 μ L x) (K.convolution μ M (lowerGrowthL1 μ L y) z)
    have ha (g k r : G) (x : E.Right) (y : E.Left) (z : E.Right) :
        S.action (g*k,r) (C.action (g,k) x y) z =
          (Q.scaleFirst L).action (g,k*r) x ((K.scaleFirst L).action (k,r) y z) := by
      simpa only [HaarBilinearKernel.scaleFirst, HaarBilinearKernel.scaleKernel_apply] using
        right_scalarRank_identity U g k r x y z
    calc
      _ = (Q.scaleFirst L).convolution μ M x ((K.scaleFirst L).convolution μ M y z) :=
        HaarBilinearKernel.convolution_assoc μ M C S (K.scaleFirst L) (Q.scaleFirst L) ha x y z
      _ = Q.convolution μ M (lowerGrowthL1 μ L x) ((K.scaleFirst L).convolution μ M y z) :=
        (convolution_lowerGrowth_left μ L M Q x _).symm
      _ = _ := congrArg (fun v => Q.convolution μ M (lowerGrowthL1 μ L x) v)
        (convolution_lowerGrowth_left μ L M K y z).symm

end Descent

end Bost.LocallyCompact
