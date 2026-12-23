module

public import Bost.KK.Unit.RotationData

@[expose] public noncomputable section
open ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.Unit.RotationData

open Analytic Statement Bost.KK.Group


universe w
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G]
  {B C : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {d e : ContinuousKasparovCycle.{_, _, _, _, w} β γ} (R : RotationData d e)

local notation "M" => d.E.hilbert
local notation "N" => e.E.hilbert
local notation "D" => SumSpace M N
local notation "H" => sumModule M N

def row (r s : ℝ) : D →L[𝕜] (M).V :=
  (r : 𝕜) • Fiber.sumProjectionLeft M N + (s : 𝕜) • R.inclusion.comp (Fiber.sumProjectionRight M N)

def column (r s : ℝ) : B →ₗ[𝕜] ((M).V →L[𝕜] D) where
  toFun b := (prodToSum M N).comp (((r : 𝕜) • d.representation b).prod ((s : 𝕜) • R.creation b))
  map_add' b c := by
    ext x
    apply SumSpace.ext
    · change (r : 𝕜) • d.representation (b+c) x =
        (r : 𝕜) • d.representation b x + (r : 𝕜) • d.representation c x
      rw [map_add, add_apply, smul_add]
    · change (s : 𝕜) • R.creation (b+c) x = (s : 𝕜) • R.creation b x + (s : 𝕜) • R.creation c x
      rw [map_add, add_apply, smul_add]
  map_smul' k b := by
    ext x
    apply SumSpace.ext
    · change (r : 𝕜) • d.representation (k • b) x = k • ((r : 𝕜) • d.representation b x)
      rw [map_smul, smul_apply, smul_comm]
    · change (s : 𝕜) • R.creation (k • b) x = k • ((s : 𝕜) • R.creation b x)
      rw [map_smul, smul_apply, smul_comm]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
@[simp] theorem row_apply (r s : ℝ) (z : D) :
    R.row r s z = (r : 𝕜) • z.1 + (s : 𝕜) • R.inclusion z.2 := rfl

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
@[simp] theorem column_apply (r s : ℝ) (b : B) (x : (M).V) :
    R.column r s b x = sumMk M N ((r : 𝕜) • d.representation b x) ((s : 𝕜) • R.creation b x) := rfl

theorem scalarSquares (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) :
    (r : 𝕜) * (r : 𝕜) + (s : 𝕜) * (s : 𝕜) = 1 := by
  rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_add, ← pow_two, ← pow_two, h, RCLike.ofReal_one]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem row_column (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) (b : B) (x : (M).V) :
    R.row r s (R.column r s b x) = d.representation b x := by
  rw [row_apply, column_apply]
  change (r : 𝕜) • ((r : 𝕜) • d.representation b x) +
    (s : 𝕜) • R.inclusion ((s : 𝕜) • R.creation b x) = _
  rw [map_smul, R.inclusion_creation, smul_smul, smul_smul, ← add_smul, scalarSquares r s h, one_smul]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem column_balance (r s : ℝ) (b c : B) (x : (M).V) :
    R.column r s b (d.representation c x) = R.column r s (b * c) x := by
  rw [column_apply, column_apply]
  apply SumSpace.ext
  · change (r : 𝕜) • d.representation b (d.representation c x) = (r : 𝕜) • d.representation (b*c) x
    rw [map_mul]; rfl
  · change (s : 𝕜) • R.creation b (d.representation c x) = (s : 𝕜) • R.creation (b*c) x
    rw [R.creation_balance]

def rotatedRepresentation (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) : B →ₙₐ[𝕜] (D →L[𝕜] D) where
  toFun b := (R.column r s b).comp (R.row r s)
  map_add' b c := ContinuousLinearMap.ext fun z => by
    simp only [comp_apply, map_add, add_apply]
  map_zero' := ContinuousLinearMap.ext fun z => by rw [comp_apply, map_zero]; rfl
  map_smul' k b := ContinuousLinearMap.ext fun z => by
    simp only [comp_apply, map_smul, smul_apply, MonoidHom.id_apply]
  map_mul' b c := ContinuousLinearMap.ext fun z => by
    change R.column r s (b*c) (R.row r s z) =
      R.column r s b (R.row r s (R.column r s c (R.row r s z)))
    rw [R.row_column r s h, R.column_balance]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem row_column_inner (r s : ℝ) (b : B) (z : D) (x : (M).V) :
    sumInner M N z (R.column r s b x) = (M).inner (R.row r s z) (d.representation b x) := by
  change (M).inner z.1 ((r : 𝕜) • d.representation b x) +
    (N).inner z.2 ((s : 𝕜) • R.creation b x) =
    (M).inner ((r : 𝕜) • z.1 + (s : 𝕜) • R.inclusion z.2) (d.representation b x)
  rw [(M).inner_smul, (N).inner_smul, R.creation_inner, (M).inner_add_left,
    (M).inner_smul_left, (M).inner_smul_left, RCLike.star_def, RCLike.conj_ofReal, RCLike.conj_ofReal]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotatedRepresentation_star (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) (b : B) :
    (H).IsAdjoint (R.rotatedRepresentation r s h b) (R.rotatedRepresentation r s h (star b)) := by
  intro x y
  change D at x y
  change sumInner M N (R.column r s b (R.row r s x)) y =
    sumInner M N x (R.column r s (star b) (R.row r s y))
  rw [← sumInner_star, R.row_column_inner, (M).inner_star, d.representation_star, R.row_column_inner]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem row_bound (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) (z : D) :
    ‖R.row r s z‖ ≤ ‖z‖ := by
  let a := R.row r s z
  let b := R.row s (-r) z
  have hs : (M).inner a a + (M).inner b b = sumInner M N z z := by
    let x : (M).V := z.1
    let y : (N).V := z.2
    change (M).inner ((r : 𝕜) • x + (s : 𝕜) • R.inclusion y)
      ((r : 𝕜) • x + (s : 𝕜) • R.inclusion y) +
      (M).inner ((s : 𝕜) • x + ((-r : ℝ) : 𝕜) • R.inclusion y)
        ((s : 𝕜) • x + ((-r : ℝ) : 𝕜) • R.inclusion y) =
        (M).inner x x + (N).inner y y
    simp only [(M).inner_add,(M).inner_add_left,(M).inner_smul,(M).inner_smul_left,
      RCLike.star_def,RCLike.conj_ofReal,smul_smul,R.inclusion_inner]
    simp only [RCLike.ofReal_neg,mul_neg,neg_mul,neg_neg,neg_smul]
    have hh := scalarSquares (𝕜 := 𝕜) r s h
    rw [show (s : 𝕜) * (r : 𝕜) = (r : 𝕜) * (s : 𝕜) from mul_comm _ _]
    calc
      _ = ((r : 𝕜) * (r : 𝕜) + (s : 𝕜) * (s : 𝕜)) • (M).inner x x +
          ((r : 𝕜) * (r : 𝕜) + (s : 𝕜) * (s : 𝕜)) • (N).inner y y := by rw [add_smul, add_smul]; abel
      _ = _ := by rw [hh,one_smul,one_smul]
  have hp : RealCStar.IsPos (sumInner M N z z - (M).inner a a) := by
    rw [← hs, add_sub_cancel_left]
    exact (M).inner_positive b
  have hn := RealCStar.IsPos.norm_le (Fact.out : IsCStar 𝕜 C) ((M).inner_positive a) hp
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← (M).inner_norm, sum_norm_sq]
  exact hn

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem column_norm (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) (b : B) (x : (M).V) :
    ‖R.column r s b x‖ = ‖d.representation b x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sum_norm_sq, ← (M).inner_norm]
  change ‖(M).inner ((r : 𝕜) • d.representation b x) ((r : 𝕜) • d.representation b x) +
      (N).inner ((s : 𝕜) • R.creation b x) ((s : 𝕜) • R.creation b x)‖ = _
  rw [(M).inner_smul, (M).inner_smul_left, (N).inner_smul, (N).inner_smul_left,
    RCLike.star_def, RCLike.conj_ofReal, RCLike.conj_ofReal, R.creation_inner, R.inclusion_creation,
    smul_smul, smul_smul, ← add_smul, scalarSquares r s h, one_smul]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotatedRepresentation_bound (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) (b : B) :
    ‖R.rotatedRepresentation r s h b‖ ≤ ‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖R.column r s b (R.row r s z)‖ ≤ _
  rw [R.column_norm r s h]
  exact ((d.representation b).le_of_opNorm_le (d.representation_bound b) _).trans
    (mul_le_mul_of_nonneg_left (R.row_bound r s h _) (norm_nonneg _))

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotatedRepresentation_factor (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) (b c : B) :
    diagOp M N (d.representation b) (e.representation b) * R.rotatedRepresentation r s h c =
      R.rotatedRepresentation r s h (b*c) := by
  ext z
  apply SumSpace.ext
  · change d.representation b ((r : 𝕜) • d.representation c (R.row r s z)) =
      (r : 𝕜) • d.representation (b*c) (R.row r s z)
    rw [map_smul, map_mul]; rfl
  · change e.representation b ((s : 𝕜) • R.creation c (R.row r s z)) =
      (s : 𝕜) • R.creation (b*c) (R.row r s z)
    rw [map_smul, R.rep]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotatedRepresentation_even (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) (b : B) :
    diagOp M N d.grading.val e.grading.val * R.rotatedRepresentation r s h b =
      R.rotatedRepresentation r s h b * diagOp M N d.grading.val e.grading.val := by
  ext z
  have hr : R.row r s (diagOp M N d.grading.val e.grading.val z) = d.grading.val (R.row r s z) := by
    change (r : 𝕜) • d.grading.val z.1 + (s : 𝕜) • R.inclusion (e.grading.val z.2) = _
    rw [R.inclusion_grading, R.row_apply, map_add, map_smul, map_smul]
  apply SumSpace.ext
  · change d.grading.val ((r : 𝕜) • d.representation b (R.row r s z)) =
      (r : 𝕜) • d.representation b (R.row r s (diagOp M N d.grading.val e.grading.val z))
    rw [hr,map_smul]
    exact congrArg (fun x : (M).V => (r : 𝕜) • x) (congrArg (fun S : (M).V →L[𝕜] (M).V => S (R.row r s z)) (d.representation_even b))
  · change e.grading.val ((s : 𝕜) • R.creation b (R.row r s z)) =
      (s : 𝕜) • R.creation b (R.row r s (diagOp M N d.grading.val e.grading.val z))
    rw [hr,map_smul,R.grading]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem row_action (r s : ℝ) (g : G) (z : D) :
    R.row r s ((sumEquivariant d.E e.E).act g z) = d.E.act g (R.row r s z) := by
  change (r : 𝕜) • d.E.act g z.1 + (s : 𝕜) • R.inclusion (e.E.act g z.2) = _
  rw [R.inclusion_action,R.row_apply,map_add,map_smul,map_smul]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem column_action (r s : ℝ) (g : G) (b : B) (x : (M).V) :
    (sumEquivariant d.E e.E).act g (R.column r s b x) =
      R.column r s (β g b) (d.E.act g x) := by
  apply SumSpace.ext
  · change d.E.act g ((r : 𝕜) • d.representation b x) = (r : 𝕜) • d.representation (β g b) (d.E.act g x)
    rw [map_smul, ← d.representation_equivariant g b, EquivariantHilbertModule.translateMap_apply,
      ← d.E.act_mul, inv_mul_cancel, d.E.act_one]
  · change e.E.act g ((s : 𝕜) • R.creation b x) = (s : 𝕜) • R.creation (β g b) (d.E.act g x)
    rw [map_smul,R.action]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotatedRepresentation_equivariant (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) (g : G) (b : B) :
    (sumEquivariant d.E e.E).translateMap g (R.rotatedRepresentation r s h b) =
      R.rotatedRepresentation r s h (β g b) := by
  ext z
  change D at z
  change (sumEquivariant d.E e.E).act g
    (R.column r s b (R.row r s ((sumEquivariant d.E e.E).act g⁻¹ z))) =
    R.column r s (β g b) (R.row r s z)
  rw [R.row_action, R.column_action, d.E.act_inv]


end Bost.KK.Unit.RotationData
