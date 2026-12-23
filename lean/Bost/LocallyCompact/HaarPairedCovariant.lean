module

public import Bost.LocallyCompact.HaarBanachOperator
public import Bost.LocallyCompact.HaarWeightedCovariant

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic

namespace Bost.LocallyCompact

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {L : ContinuousLength G}
    {E : BanachPair 𝕜 B}

structure WeightedPairedCovariance (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B)
    (L : ContinuousLength G) (E : BanachPair 𝕜 B) where
  group : WeightedBanachPairAction L E β.toMonoidHom
  right : WeightedCovariantRepresentation α L E.Right
  right_group : right.action = group.rightAction
  left : A →L[𝕜] E.Left →L[𝕜] E.Left
  left_bound (a : A) : ‖left a‖ ≤ ‖a‖
  left_mul (a b : A) (x : E.Left) : left (a * b) x = left b (left a x)
  left_covariance (g : G) (a : A) (x : E.Left) :
    group.leftAction.action g (left a x) = left (α g a) (group.leftAction.action g x)
  module_operator (a : A) : E.IsModuleOperator (left a, right.representation a)

namespace WeightedPairedCovariance

variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [α.StronglyContinuous] [β.StronglyContinuous]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
    [NormedSpace ℝ E.Left] [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Left] [IsScalarTower ℝ 𝕜 E.Right]
    (P : WeightedPairedCovariance α β L E) (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

def haarSourceLeftKernel : HaarBilinearKernel G 𝕜 E.Left A E.Left where
  action z := (L.weight z.2)⁻¹ • (((ContinuousLinearMap.compL 𝕜 E.Left E.Left E.Left)
    (P.group.leftAction.action z.2⁻¹).toContinuousLinearMap).comp P.left).flip
  continuous_eval := by
    have hW : Continuous (fun g : G => (L.weight g)⁻¹) :=
      (Real.continuous_exp.comp L.continuous_toFun).inv₀ fun g => (Real.exp_pos (L g)).ne'
    have hP : Continuous (fun z : (G × G) × (E.Left × A) => P.left z.2.2 z.2.1) :=
      (P.left.continuous.comp continuous_snd.snd).clm_apply continuous_snd.fst
    exact (hW.comp continuous_fst.snd).smul (P.group.leftAction.continuous_apply.comp
      (continuous_fst.snd.inv.prodMk hP))
  bound := 1
  bound_nonneg := zero_le_one
  norm_action_le _ k x a := by
    change ‖(L.weight k)⁻¹ • P.group.leftAction.action k⁻¹ (P.left a x)‖ ≤ 1 * (‖x‖ * ‖a‖)
    have hpos : 0 < L.weight k := Real.exp_pos _
    rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    have h₁ := (P.group.leftAction.inverse_growth k (P.left a x)).trans
      (mul_le_mul_of_nonneg_left ((P.left a).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right (P.left_bound a) (norm_nonneg _))) hpos.le)
    refine (mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hpos.le)).trans_eq ?_
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, mul_comm]

def haarPairedRepresentation (M : ContinuousLength G) (a : WeightedHaarCrossedProduct α μ (M.add L)) :
    (haarDescendedBanachPair β μ M E).Operator :=
  (((P.haarSourceLeftKernel.convolution μ M).flip) a, P.right.haarDescentRepresentation μ M a)

theorem haarPairedRepresentation_isModuleOperator (M : ContinuousLength G)
    (a : WeightedHaarCrossedProduct α μ (M.add L)) :
    (haarDescendedBanachPair β μ M E).IsModuleOperator (P.haarPairedRepresentation μ M a) := by
  let S := P.haarSourceLeftKernel
  let R := P.right.haarActionKernel
  let Pₗ := haarLeftKernel β E
  let Pᵣ := haarRightKernel β E
  let K := haarPairKernel β E
  have hL (g k r : G) (b : B) (x : E.Left) (a' : A) :
      S.action (g * k, r) (Pₗ.action (g,k) b x) a' =
        Pₗ.action (g,k*r) b (S.action (k,r) x a') := by
    change (L.weight r)⁻¹ • P.group.leftAction.action r⁻¹ (P.left a' (E.left (β (g*k)⁻¹ b) x)) =
      E.left (β (g*(k*r))⁻¹ b) ((L.weight r)⁻¹ • P.group.leftAction.action r⁻¹ (P.left a' x))
    rw [show P.left a' (E.left (β (g*k)⁻¹ b) x) = E.left (β (g*k)⁻¹ b) (P.left a' x)
      from (P.module_operator a').left_linear _ _, P.group.left_compatible, ← β.mul_apply, map_smul_of_tower]
    simp only [mul_inv_rev, mul_assoc]
  have hR (g k r : G) (a' : A) (x : E.Right) (b : B) :
      R.action (g,k*r) a' (Pᵣ.action (k,r) x b) =
        Pᵣ.action (g*k,r) (R.action (g,k) a' x) b := by
    change (L.weight g)⁻¹ • P.right.homogeneous g a' (E.right (β k b) x) =
      E.right (β (g*k) b) ((L.weight g)⁻¹ • P.right.homogeneous g a' x)
    rw [WeightedCovariantRepresentation.homogeneous_apply, WeightedCovariantRepresentation.homogeneous_apply,
      P.right_group, P.group.right_compatible, ← β.mul_apply, map_smul_of_tower]
    exact congrArg ((L.weight g)⁻¹ • ·) ((P.module_operator a').right_linear _ _)
  have hK (g k r : G) (x : E.Left) (a' : A) (y : E.Right) :
      K.action (g*k,r) (S.action (g,k) x a') y = K.action (g,k*r) x (R.action (k,r) a' y) := by
    change β (g*k) (E.pairing ((L.weight k)⁻¹ • P.group.leftAction.action k⁻¹ (P.left a' x)) y) =
      β g (E.pairing x ((L.weight k)⁻¹ • P.right.homogeneous k a' y))
    have he (g : G) (s : ℝ) (b : B) : β g (s • b) = s • β g b :=
      LinearMapClass.map_smul_of_tower (β.toContinuousLinearMap g) s b
    simp only [WeightedCovariantRepresentation.homogeneous_apply, map_smul_of_tower, _root_.smul_apply, he]
    congr 1
    have h (v : E.Left) : P.group.leftAction.action k (P.group.leftAction.action k⁻¹ v) = v := by
      change (P.group.leftAction.action k * P.group.leftAction.action k⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [β.mul_apply, ← P.group.pairing_compatible, h, ← P.right_group]
    exact congrArg (β g) ((P.module_operator a').pairing x (P.right.action.action k y))
  constructor
  · intro b x
    exact HaarBilinearKernel.convolution_assoc μ M _ _ _ _ hL b x a
  · intro b x
    exact (HaarBilinearKernel.convolution_assoc μ M _ _ _ _ (fun _ _ _ _ _ _ => (hR _ _ _ _ _ _).symm) a x b).symm
  · intro x y
    exact HaarBilinearKernel.convolution_assoc μ M _ _ _ _ hK x a y

theorem haarPairedRepresentation_mul_left (M : ContinuousLength G) (a b : WeightedHaarCrossedProduct α μ (M.add L)) :
    (P.haarPairedRepresentation μ M (a * b)).1 =
      (P.haarPairedRepresentation μ M b).1 * (P.haarPairedRepresentation μ M a).1 := by
  apply ContinuousLinearMap.ext
  intro x
  let F := P.haarSourceLeftKernel
  change F.convolution μ M x (a * b : WeightedHaarCrossedProduct α μ (M.add L)) =
    F.convolution μ M (F.convolution μ M x a) b
  erw [← WeightedCovariantRepresentation.coefficientGrowthKernel_mul μ M a b]
  symm
  apply HaarBilinearKernel.convolution_assoc
  intro g k r v a' b'
  change (L.weight r)⁻¹ • P.group.leftAction.action r⁻¹
      (P.left b' ((L.weight k)⁻¹ • P.group.leftAction.action k⁻¹ (P.left a' v))) =
    (L.weight (k*r))⁻¹ • P.group.leftAction.action (k*r)⁻¹
      (P.left (haarWeightRatio L k r • (a' * α k b')) v)
  have h : P.left b' (P.group.leftAction.action k⁻¹ (P.left a' v)) =
      P.group.leftAction.action k⁻¹ (P.left (α k b') (P.left a' v)) := by
    rw [P.left_covariance k⁻¹ (α k b') (P.left a' v), ← α.mul_apply, inv_mul_cancel, α.one_apply]
  rw [map_smul_of_tower, map_smul_of_tower, h, ← P.left_mul]
  have hU (x : E.Left) : P.group.leftAction.action r⁻¹ (P.group.leftAction.action k⁻¹ x) =
      P.group.leftAction.action (k*r)⁻¹ x := by
    change (P.group.leftAction.action r⁻¹ * P.group.leftAction.action k⁻¹) x = _
    rw [← map_mul, mul_inv_rev]
  have hS (g : G) (s : ℝ) (x : E.Left) : P.group.leftAction.action g (s • x) =
      s • P.group.leftAction.action g x :=
    LinearMapClass.map_smul_of_tower (P.group.leftAction.action g).toContinuousLinearMap s x
  simp only [hS, _root_.smul_apply, hU, smul_smul]
  congr 1
  simp only [haarWeightRatio, ContinuousLength.weight]
  field_simp

theorem haarPairedRepresentation_mul_right (M : ContinuousLength G) (a b : WeightedHaarCrossedProduct α μ (M.add L)) :
    (P.haarPairedRepresentation μ M (a * b)).2 =
      (P.haarPairedRepresentation μ M a).2 * (P.haarPairedRepresentation μ M b).2 :=
  map_mul (P.right.haarDescentRepresentation μ M) a b

end WeightedPairedCovariance
end Bost.LocallyCompact
