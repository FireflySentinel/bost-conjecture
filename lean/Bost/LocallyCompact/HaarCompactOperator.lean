module

public import Bost.LocallyCompact.HaarBanachOperator
public import Bost.LocallyCompact.BanachPairCompactAction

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
    {β : IsometricAction 𝕜 G B} [β.StronglyContinuous]
    {L : ContinuousLength G} {E : BanachPair 𝕜 B}
    (U : WeightedBanachPairAction L E β.toMonoidHom)
    [NormedSpace ℝ E.Left] [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Left] [IsScalarTower ℝ 𝕜 E.Right]

abbrev rightPart : E.compactOperators →L[𝕜] (E.Right →L[𝕜] E.Right) :=
  (ContinuousLinearMap.snd 𝕜 (E.Left →L[𝕜] E.Left) (E.Right →L[𝕜] E.Right)).comp E.compactOperators.subtypeL

abbrev leftPart : E.compactOperators →L[𝕜] (E.Left →L[𝕜] E.Left) :=
  (ContinuousLinearMap.fst 𝕜 (E.Left →L[𝕜] E.Left) (E.Right →L[𝕜] E.Right)).comp E.compactOperators.subtypeL

def haarCompactRightKernel : HaarBilinearKernel G 𝕜 E.compactOperators E.Right E.Right where
  action z := (L.weight z.1)⁻¹ • ((ContinuousLinearMap.compL 𝕜 E.Right E.Right E.Right).flip
    (U.rightAction.action z.1).toContinuousLinearMap).comp rightPart
  continuous_eval := by
    have hw : Continuous fun g : G => (L.weight g)⁻¹ :=
      (Real.continuous_exp.comp L.continuous_toFun).inv₀ fun g => (Real.exp_pos (L g)).ne'
    exact (hw.comp continuous_fst.fst).smul ((rightPart (E := E) |>.continuous.comp continuous_snd.fst).clm_apply
      (U.rightAction.continuous_apply.comp (continuous_fst.fst.prodMk continuous_snd.snd)))
  bound := 1
  bound_nonneg := zero_le_one
  norm_action_le g _ T x := by
    change ‖(L.weight g)⁻¹ • T.val.2 (U.rightAction.action g x)‖ ≤ 1 * (‖T‖ * ‖x‖)
    have hpos : 0 < L.weight g := Real.exp_pos _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le), one_mul]
    calc
      _ ≤ (L.weight g)⁻¹ * (‖T.val.2‖ * ‖U.rightAction.action g x‖) :=
        mul_le_mul_of_nonneg_left (le_opNorm _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ (L.weight g)⁻¹ * (‖T‖ * (L.weight g * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (le_max_right _ _) (U.rightAction.growth g x)
          (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr hpos.le)
      _ = _ := by rw [← mul_assoc ‖T‖, mul_comm ‖T‖, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

def haarCompactLeftKernel : HaarBilinearKernel G 𝕜 E.Left E.compactOperators E.Left where
  action z := (L.weight z.2)⁻¹ • (((ContinuousLinearMap.compL 𝕜 E.Left E.Left E.Left)
    (U.leftAction.action z.2⁻¹).toContinuousLinearMap).comp leftPart).flip
  continuous_eval := by
    have hw : Continuous fun g : G => (L.weight g)⁻¹ :=
      (Real.continuous_exp.comp L.continuous_toFun).inv₀ fun g => (Real.exp_pos (L g)).ne'
    have hT : Continuous fun z : (G × G) × (E.Left × E.compactOperators) => z.2.2.val.1 z.2.1 :=
      (leftPart.continuous.comp continuous_snd.snd).clm_apply continuous_snd.fst
    exact (hw.comp continuous_fst.snd).smul
      (U.leftAction.continuous_apply.comp (continuous_fst.snd.inv.prodMk hT))
  bound := 1
  bound_nonneg := zero_le_one
  norm_action_le _ g x T := by
    change ‖(L.weight g)⁻¹ • U.leftAction.action g⁻¹ (T.val.1 x)‖ ≤ 1 * (‖x‖ * ‖T‖)
    have hpos : 0 < L.weight g := Real.exp_pos _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le), one_mul]
    calc
      _ ≤ (L.weight g)⁻¹ * (L.weight g * ‖T.val.1 x‖) :=
        mul_le_mul_of_nonneg_left (U.leftAction.inverse_growth g (T.val.1 x)) (inv_nonneg.mpr hpos.le)
      _ = ‖T.val.1 x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ ‖T‖ * ‖x‖ := (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      _ = _ := mul_comm _ _

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [β.StronglyContinuous] [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left] in
theorem haarCompactRightKernel_apply (g k : G) (T : E.compactOperators) (x : E.Right) :
    (haarCompactRightKernel U).action (g,k) T x = (L.weight g)⁻¹ • T.val.2 (U.rightAction.action g x) := rfl

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [β.StronglyContinuous] [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right] in
theorem haarCompactLeftKernel_apply (g k : G) (x : E.Left) (T : E.compactOperators) :
    (haarCompactLeftKernel U).action (g,k) x T = (L.weight k)⁻¹ • U.leftAction.action k⁻¹ (T.val.1 x) := rfl

variable (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (M : ContinuousLength G)

local instance compactCoefficientGroup : NormedAddCommGroup ↥E.compactOperators :=
  Submodule.normedAddCommGroup E.compactOperators

local instance compactCoefficientSpace : NormedSpace 𝕜 ↥E.compactOperators :=
  Submodule.normedSpace E.compactOperators

instance compactHaarNormedGroup : NormedAddCommGroup (Lp E.compactOperators 1 μ) :=
  Lp.instNormedAddCommGroup

local instance compactHaarSemiNormedGroup : SeminormedAddCommGroup (Lp E.compactOperators 1 μ) :=
  (compactHaarNormedGroup (E := E) μ).toSeminormedAddCommGroup

local instance compactHaarAddCommMonoid : AddCommMonoid (Lp E.compactOperators 1 μ) :=
  (compactHaarNormedGroup (E := E) μ).toAddCommGroup.toAddCommMonoid

local instance compactHaarAddMonoid : AddMonoid (Lp E.compactOperators 1 μ) :=
  (compactHaarAddCommMonoid (E := E) μ).toAddMonoid

instance compactHaarTopology : TopologicalSpace (Lp E.compactOperators 1 μ) :=
  (@NormedAddCommGroup.toMetricSpace _ (compactHaarNormedGroup (E := E) μ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

instance compactHaarNormedSpace : NormedSpace 𝕜 (Lp E.compactOperators 1 μ) :=
  Lp.instNormedSpace

def haarCompactConvolution : Lp E.compactOperators 1 μ →L[𝕜]
     ((Lp E.Left 1 μ →L[𝕜] Lp E.Left 1 μ) × (Lp E.Right 1 μ →L[𝕜] Lp E.Right 1 μ)) :=
  (((haarCompactLeftKernel U).convolution μ M).flip).prod ((haarCompactRightKernel U).convolution μ M)

omit [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [β.StronglyContinuous] in
theorem haarCompactConvolution_norm_le (a : Lp E.compactOperators 1 μ) : ‖haarCompactConvolution U μ M a‖ ≤ ‖a‖ := by
  change max ‖((haarCompactLeftKernel U).convolution μ M).flip a‖
    ‖(haarCompactRightKernel U).convolution μ M a‖ ≤ ‖a‖
  apply max_le
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa only [flip_apply, haarCompactLeftKernel, one_mul, mul_comm ‖a‖] using
      (haarCompactLeftKernel U).convolution_norm_le μ M x a
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa only [haarCompactRightKernel, one_mul] using (haarCompactRightKernel U).convolution_norm_le μ M a x

theorem haarCompactConvolution_isModuleOperator (a : Lp E.compactOperators 1 μ) :
    (haarDescendedBanachPair β μ M E).IsModuleOperator (haarCompactConvolution U μ M a) := by
  let S := haarCompactLeftKernel U
  let R := haarCompactRightKernel U
  let Pₗ := haarLeftKernel β E
  let Pᵣ := haarRightKernel β E
  let K := haarPairKernel β E
  have hL (g k r : G) (b : B) (x : E.Left) (T : E.compactOperators) :
      S.action (g * k, r) (Pₗ.action (g,k) b x) T =
        Pₗ.action (g,k*r) b (S.action (k,r) x T) := by
    change (L.weight r)⁻¹ • U.leftAction.action r⁻¹ (T.val.1 (E.left (β (g*k)⁻¹ b) x)) =
      E.left (β (g*(k*r))⁻¹ b) ((L.weight r)⁻¹ • U.leftAction.action r⁻¹ (T.val.1 x))
    rw [(E.compact_isModuleOperator T.property).left_linear, U.left_compatible, ← β.mul_apply, map_smul_of_tower]
    simp only [mul_inv_rev, mul_assoc]
  have hR (g k r : G) (T : E.compactOperators) (x : E.Right) (b : B) :
      Pᵣ.action (g*k,r) (R.action (g,k) T x) b =
        R.action (g,k*r) T (Pᵣ.action (k,r) x b) := by
    change E.right (β (g*k) b) ((L.weight g)⁻¹ • T.val.2 (U.rightAction.action g x)) =
      (L.weight g)⁻¹ • T.val.2 (U.rightAction.action g (E.right (β k b) x))
    rw [map_smul_of_tower, U.right_compatible, ← β.mul_apply,
      (E.compact_isModuleOperator T.property).right_linear]
  have hK (g k r : G) (x : E.Left) (T : E.compactOperators) (y : E.Right) :
      K.action (g*k,r) (S.action (g,k) x T) y = K.action (g,k*r) x (R.action (k,r) T y) := by
    change β (g*k) (E.pairing ((L.weight k)⁻¹ • U.leftAction.action k⁻¹ (T.val.1 x)) y) =
      β g (E.pairing x ((L.weight k)⁻¹ • T.val.2 (U.rightAction.action k y)))
    have hs (g : G) (s : ℝ) (b : B) : β g (s • b) = s • β g b :=
      LinearMapClass.map_smul_of_tower (β.toContinuousLinearMap g) s b
    simp only [map_smul_of_tower, _root_.smul_apply, hs]
    congr 1
    have h (v : E.Left) : U.leftAction.action k (U.leftAction.action k⁻¹ v) = v := by
      change (U.leftAction.action k * U.leftAction.action k⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [β.mul_apply, ← U.pairing_compatible, h, (E.compact_isModuleOperator T.property).pairing]
  constructor
  · intro b x
    exact HaarBilinearKernel.convolution_assoc μ M _ _ _ _ hL b x a
  · intro b x
    exact (HaarBilinearKernel.convolution_assoc μ M _ _ _ _ hR a x b).symm
  · intro x y
    exact HaarBilinearKernel.convolution_assoc μ M _ _ _ _ hK x a y

end Bost.LocallyCompact
