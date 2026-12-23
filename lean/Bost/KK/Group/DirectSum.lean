module

public import Bost.KK.Group.Order
public import Bost.Analytic.KasparovCycle
public import Bost.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.KK.Group

open Bost.Analytic Bost.Statement

section Space

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] (M N : HilbertModule 𝕜 B)

def SumSpace : Type _ := M.V × N.V

instance : AddCommGroup (SumSpace M N) := inferInstanceAs (AddCommGroup (M.V × N.V))

instance : Module 𝕜 (SumSpace M N) := inferInstanceAs (Module 𝕜 (M.V × N.V))

def sumMk (x : M.V) (y : N.V) : SumSpace M N := (x, y)

def sumInner (z w : SumSpace M N) : B := M.inner z.1 w.1 + N.inner z.2 w.2

def sumRight (b : B) (z : SumSpace M N) : SumSpace M N := sumMk M N (M.right b z.1) (N.right b z.2)

instance : Norm (SumSpace M N) := ⟨fun z => Real.sqrt ‖sumInner M N z z‖⟩

variable {M N}

theorem SumSpace.ext {z w : SumSpace M N} (h₁ : z.1 = w.1) (h₂ : z.2 = w.2) : z = w :=
  Prod.ext h₁ h₂

theorem sum_norm_def (z : SumSpace M N) : ‖z‖ = Real.sqrt ‖sumInner M N z z‖ := rfl

theorem sum_norm_sq (z : SumSpace M N) : ‖z‖ ^ 2 = ‖sumInner M N z z‖ :=
  Real.sq_sqrt (norm_nonneg _)

theorem inner_sub_left' (x y z : M.V) : M.inner (x - y) z = M.inner x z - M.inner y z := by
  rw [← M.inner_star, M.inner_sub_right, star_sub, M.inner_star, M.inner_star]

theorem sumInner_add_right (z w v : SumSpace M N) :
    sumInner M N z (w + v) = sumInner M N z w + sumInner M N z v := by
  change M.inner z.1 (w.1 + v.1) + N.inner z.2 (w.2 + v.2) = _
  rw [M.inner_add, N.inner_add, sumInner, sumInner]
  abel

theorem sumInner_add_left (z w v : SumSpace M N) :
    sumInner M N (z + w) v = sumInner M N z v + sumInner M N w v := by
  change M.inner (z.1 + w.1) v.1 + N.inner (z.2 + w.2) v.2 = _
  rw [M.inner_add_left, N.inner_add_left, sumInner, sumInner]
  abel

theorem sumInner_sub_right (z w v : SumSpace M N) :
    sumInner M N z (w - v) = sumInner M N z w - sumInner M N z v := by
  change M.inner z.1 (w.1 - v.1) + N.inner z.2 (w.2 - v.2) = _
  rw [M.inner_sub_right, N.inner_sub_right, sumInner, sumInner]
  abel

theorem sumInner_sub_left (z w v : SumSpace M N) :
    sumInner M N (z - w) v = sumInner M N z v - sumInner M N w v := by
  change M.inner (z.1 - w.1) v.1 + N.inner (z.2 - w.2) v.2 = _
  rw [inner_sub_left', inner_sub_left', sumInner, sumInner]
  abel

theorem sumInner_smul_right (r : 𝕜) (z w : SumSpace M N) :
    sumInner M N z (r • w) = r • sumInner M N z w := by
  change M.inner z.1 (r • w.1) + N.inner z.2 (r • w.2) = _
  rw [M.inner_smul, N.inner_smul, sumInner, smul_add]

theorem sumInner_right_right (b : B) (z w : SumSpace M N) :
    sumInner M N z (sumRight M N b w) = sumInner M N z w * b := by
  change M.inner z.1 (M.right b w.1) + N.inner z.2 (N.right b w.2) = _
  rw [M.inner_right, N.inner_right, sumInner, add_mul]

theorem sumInner_right_left (b : B) (z w : SumSpace M N) :
    sumInner M N (sumRight M N b z) w = star b * sumInner M N z w := by
  change M.inner (M.right b z.1) w.1 + N.inner (N.right b z.2) w.2 = _
  rw [M.inner_right_left, N.inner_right_left, sumInner, mul_add]

theorem sumInner_star (z w : SumSpace M N) : star (sumInner M N z w) = sumInner M N w z := by
  simp only [sumInner, star_add, M.inner_star, N.inner_star]

theorem sumInner_zero_left (z : SumSpace M N) : sumInner M N 0 z = 0 := by
  change M.inner 0 z.1 + N.inner 0 z.2 = 0
  rw [M.inner_zero_left, N.inner_zero_left, add_zero]

theorem sumInner_self_right (b : B) (z : SumSpace M N) :
    sumInner M N (sumRight M N b z) (sumRight M N b z) = star b * sumInner M N z z * b := by
  rw [sumInner_right_left, sumInner_right_right, mul_assoc]

variable [StarModule 𝕜 B]

theorem sumInner_smul_left (r : 𝕜) (z w : SumSpace M N) :
    sumInner M N (r • z) w = star r • sumInner M N z w := by
  change M.inner (r • z.1) w.1 + N.inner (r • z.2) w.2 = _
  rw [M.inner_smul_left, N.inner_smul_left, sumInner, smul_add]

end Space

section Normed


variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] {M N : HilbertModule 𝕜 B}

theorem sumInner_isSq (z : SumSpace M N) : IsSq (sumInner M N z z) :=
  IsSq.add 𝕜 (M.inner_positive z.1) (N.inner_positive z.2)

theorem sumInner_sq_le (z w : SumSpace M N) :
    ‖sumInner M N z w‖ ^ 2 ≤ ‖sumInner M N z z‖ * ‖sumInner M N w w‖ :=
  norm_sq_le_of_isSq 𝕜 (sumInner M N) (sumRight M N) sumInner_sub_left sumInner_sub_right
    sumInner_right_left sumInner_right_right sumInner_star sumInner_isSq z w

theorem sumInner_norm_le (z w : SumSpace M N) : ‖sumInner M N z w‖ ≤ ‖z‖ * ‖w‖ :=
  calc ‖sumInner M N z w‖ = Real.sqrt (‖sumInner M N z w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖sumInner M N z z‖ * ‖sumInner M N w w‖) := Real.sqrt_le_sqrt (sumInner_sq_le z w)
    _ = ‖z‖ * ‖w‖ := Real.sqrt_mul (norm_nonneg _) _

theorem sumCore : NormedSpace.Core 𝕜 (SumSpace M N) where
  norm_nonneg _ := Real.sqrt_nonneg _
  norm_smul c z := by
    rw [sum_norm_def, sum_norm_def, sumInner_smul_left, sumInner_smul_right, norm_smul, norm_smul,
      norm_star, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (norm_nonneg _)]
  norm_triangle z w := by
    have hz : 0 ≤ ‖z‖ := Real.sqrt_nonneg _
    have hw : 0 ≤ ‖w‖ := Real.sqrt_nonneg _
    have hzw : 0 ≤ ‖z + w‖ := Real.sqrt_nonneg _
    have h₀ : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := by
      rw [sum_norm_sq (z + w), sumInner_add_left, sumInner_add_right, sumInner_add_right]
      have h₁ := norm_add_le (sumInner M N z z + sumInner M N z w)
        (sumInner M N w z + sumInner M N w w)
      have h₂ := norm_add_le (sumInner M N z z) (sumInner M N z w)
      have h₃ := norm_add_le (sumInner M N w z) (sumInner M N w w)
      have h₄ := sumInner_norm_le z w
      have h₅ := sumInner_norm_le w z
      have h₆ := sum_norm_sq z
      have h₇ := sum_norm_sq w
      nlinarith
    exact (pow_le_pow_iff_left₀ hzw (add_nonneg hz hw) two_ne_zero).mp h₀
  norm_eq_zero_iff z := by
    constructor
    · intro h
      have h₂ : ‖sumInner M N z z‖ = 0 := by rw [← sum_norm_sq, h]; ring
      have h₃ : sumInner M N z z = 0 := norm_eq_zero.mp h₂
      have h₄ : M.inner z.1 z.1 = 0 :=
        IsSq.eq_zero_of_add 𝕜 (M.inner_positive _) (N.inner_positive _) h₃
      have h₅ : N.inner z.2 z.2 = 0 :=
        IsSq.eq_zero_of_add 𝕜 (N.inner_positive _) (M.inner_positive _)
          (by rw [add_comm]; exact h₃)
      have e₁ : ‖z.1‖ ^ 2 = 0 := by rw [← M.inner_norm, h₄, norm_zero]
      have e₂ : ‖z.2‖ ^ 2 = 0 := by rw [← N.inner_norm, h₅, norm_zero]
      exact SumSpace.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp e₁))
        (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp e₂))
    · rintro rfl
      rw [sum_norm_def, sumInner_zero_left, norm_zero, Real.sqrt_zero]

instance : NormedAddCommGroup (SumSpace M N) := NormedAddCommGroup.ofCore sumCore

instance : NormedSpace 𝕜 (SumSpace M N) := NormedSpace.ofCore sumCore

theorem sum_norm_fst_le (z : SumSpace M N) : ‖z.1‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sum_norm_sq, ← M.inner_norm]
  exact IsSq.norm_le_add 𝕜 (M.inner_positive _) (N.inner_positive _)

theorem sum_norm_snd_le (z : SumSpace M N) : ‖z.2‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sum_norm_sq, ← N.inner_norm, sumInner, add_comm]
  exact IsSq.norm_le_add 𝕜 (N.inner_positive _) (M.inner_positive _)

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem sum_norm_mk_le (x : M.V) (y : N.V) : ‖sumMk M N x y‖ ≤ ‖x‖ + ‖y‖ := by
  apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [sum_norm_sq]
  have h : ‖sumInner M N (sumMk M N x y) (sumMk M N x y)‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [← M.inner_norm, ← N.inner_norm]
    exact norm_add_le _ _
  nlinarith [norm_nonneg x, norm_nonneg y]

theorem sum_norm_mk_left (x : M.V) : ‖sumMk M N x 0‖ = ‖x‖ := by
  have h : ‖sumMk M N x 0‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [sum_norm_sq]
    change ‖M.inner x x + N.inner 0 0‖ = _
    rw [N.inner_zero_left, add_zero, M.inner_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem sum_norm_mk_right (y : N.V) : ‖sumMk M N 0 y‖ = ‖y‖ := by
  have h : ‖sumMk M N 0 y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [sum_norm_sq]
    change ‖M.inner 0 0 + N.inner y y‖ = _
    rw [M.inner_zero_left, zero_add, N.inner_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

variable (M N)

def sumToProd : SumSpace M N →L[𝕜] M.V × N.V :=
  LinearMap.mkContinuous (LinearEquiv.refl 𝕜 (M.V × N.V) : SumSpace M N ≃ₗ[𝕜] M.V × N.V).toLinearMap 1
    fun z => by
      rw [one_mul]
      exact max_le (sum_norm_fst_le z) (sum_norm_snd_le z)

def prodToSum : M.V × N.V →L[𝕜] SumSpace M N :=
  LinearMap.mkContinuous
    (LinearEquiv.refl 𝕜 (M.V × N.V) : SumSpace M N ≃ₗ[𝕜] M.V × N.V).symm.toLinearMap 2
    fun p => (sum_norm_mk_le p.1 p.2).trans (by
      rw [two_mul]
      exact add_le_add (norm_fst_le p) (norm_snd_le p))

def sumCoordL : SumSpace M N ≃L[𝕜] M.V × N.V where
  toLinearEquiv := (LinearEquiv.refl 𝕜 (M.V × N.V) : SumSpace M N ≃ₗ[𝕜] M.V × N.V)
  continuous_toFun := (sumToProd M N).continuous
  continuous_invFun := (prodToSum M N).continuous

instance : CompleteSpace (SumSpace M N) :=
  (completeSpace_congr (e := (sumCoordL M N).toLinearEquiv.toEquiv)
    (sumCoordL M N).isUniformEmbedding).mpr inferInstance

theorem sumRight_bound (b : B) (z : SumSpace M N) : ‖sumRight M N b z‖ ≤ ‖b‖ * ‖z‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [sum_norm_sq, mul_pow, sum_norm_sq, sumInner_self_right]
  calc ‖star b * sumInner M N z z * b‖ ≤ ‖star b‖ * ‖sumInner M N z z‖ * ‖b‖ := norm_mul₃_le
    _ = ‖b‖ ^ 2 * ‖sumInner M N z z‖ := by rw [norm_star]; ring

def sumRightLinear : B →ₗ[𝕜] SumSpace M N →ₗ[𝕜] SumSpace M N :=
  LinearMap.mk₂ 𝕜 (fun b z => sumRight M N b z)
    (fun b c z => SumSpace.ext (map_add (M.right.flip z.1) b c) (map_add (N.right.flip z.2) b c))
    (fun r b z => SumSpace.ext (map_smul (M.right.flip z.1) r b) (map_smul (N.right.flip z.2) r b))
    (fun b z w => SumSpace.ext (map_add (M.right b) z.1 w.1) (map_add (N.right b) z.2 w.2))
    (fun r b z => SumSpace.ext (map_smul (M.right b) r z.1) (map_smul (N.right b) r z.2))

def sumModule : HilbertModule 𝕜 B where
  V := SumSpace M N
  normedGroup := inferInstance
  normedSpace := inferInstance
  complete := inferInstance
  right := (sumRightLinear M N).mkContinuous₂ 1
    (fun b z => (sumRight_bound M N b z).trans_eq (by rw [one_mul]))
  right_mul b d z := SumSpace.ext (M.right_mul b d z.1) (N.right_mul b d z.2)
  right_bound := sumRight_bound M N
  inner := sumInner M N
  inner_add := sumInner_add_right
  inner_smul := sumInner_smul_right
  inner_right z w b := sumInner_right_right b z w
  inner_star := sumInner_star
  inner_positive := sumInner_isSq
  inner_norm z := (sum_norm_sq z).symm
  inner_bound := sumInner_norm_le

theorem sumModule_right_apply (b : B) (z : SumSpace M N) :
    (sumModule M N).right b z = sumRight M N b z := rfl

def diagOp (S : M.V →L[𝕜] M.V) (T : N.V →L[𝕜] N.V) : SumSpace M N →L[𝕜] SumSpace M N :=
  (prodToSum M N).comp ((S.prodMap T).comp (sumToProd M N))

theorem diagOp_fst (S : M.V →L[𝕜] M.V) (T : N.V →L[𝕜] N.V) (z : SumSpace M N) :
    (diagOp M N S T z).1 = S z.1 := rfl

theorem diagOp_snd (S : M.V →L[𝕜] M.V) (T : N.V →L[𝕜] N.V) (z : SumSpace M N) :
    (diagOp M N S T z).2 = T z.2 := rfl

theorem norm_diagOp_le (S : M.V →L[𝕜] M.V) (T : N.V →L[𝕜] N.V) :
    ‖diagOp M N S T‖ ≤ ‖S‖ + ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    fun z => ?_
  calc ‖diagOp M N S T z‖ = ‖sumMk M N (S z.1) (T z.2)‖ := rfl
    _ ≤ ‖S z.1‖ + ‖T z.2‖ := sum_norm_mk_le _ _
    _ ≤ ‖S‖ * ‖z‖ + ‖T‖ * ‖z‖ := add_le_add
        ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (sum_norm_fst_le z) (norm_nonneg _)))
        ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (sum_norm_snd_le z) (norm_nonneg _)))
    _ = (‖S‖ + ‖T‖) * ‖z‖ := by ring

def diagOpCLM : (M.V →L[𝕜] M.V) × (N.V →L[𝕜] N.V) →L[𝕜] (SumSpace M N →L[𝕜] SumSpace M N) where
  toFun x := diagOp M N x.1 x.2
  map_add' x y := ContinuousLinearMap.ext fun _ => SumSpace.ext (add_apply x.1 y.1 _)
    (add_apply x.2 y.2 _)
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl
  cont := continuous_const.clm_comp
    ((ContinuousLinearMap.prodMapL 𝕜 M.V M.V N.V N.V).continuous.clm_comp continuous_const)

@[simp] theorem diagOpCLM_apply (S : M.V →L[𝕜] M.V) (T : N.V →L[𝕜] N.V) :
    diagOpCLM M N (S, T) = diagOp M N S T := rfl

def diagAlgHom :
    ((M.V →L[𝕜] M.V) × (N.V →L[𝕜] N.V)) →ₐ[𝕜] (SumSpace M N →L[𝕜] SumSpace M N) where
  toFun x := diagOp M N x.1 x.2
  map_one' := ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl
  map_zero' := ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl
  map_add' x y := map_add (diagOpCLM M N) x y
  commutes' _ := ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl

@[simp] theorem diagAlgHom_apply (S : M.V →L[𝕜] M.V) (T : N.V →L[𝕜] N.V) :
    diagAlgHom M N (S, T) = diagOp M N S T := rfl

theorem diagOp_isAdjoint {S S' : M.V →L[𝕜] M.V} {T T' : N.V →L[𝕜] N.V}
    (hs : M.IsAdjoint S S') (ht : N.IsAdjoint T T') :
    (sumModule M N).IsAdjoint (diagOp M N S T) (diagOp M N S' T') := by
  intro z w
  change M.inner (S z.1) w.1 + N.inner (T z.2) w.2 = M.inner z.1 (S' w.1) + N.inner z.2 (T' w.2)
  rw [hs, ht]

def diagAdj : M.adjointable × N.adjointable →⋆ₐ[𝕜] (sumModule M N).adjointable where
  toFun x := ⟨diagOp M N x.1.val x.2.val, diagOp M N (star x.1).val (star x.2).val,
    diagOp_isAdjoint M N (M.isAdjoint_star x.1) (N.isAdjoint_star x.2)⟩
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl)
  map_mul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl)
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl)
  map_add' x y := Subtype.ext (map_add (diagOpCLM M N) (x.1.val, x.2.val) (y.1.val, y.2.val))
  commutes' _ := Subtype.ext (ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl)
  map_star' x := by
    apply Subtype.ext
    symm
    let d : (sumModule M N).adjointable := ⟨diagOp M N x.1.val x.2.val,
      diagOp M N (star x.1).val (star x.2).val,
      diagOp_isAdjoint M N (M.isAdjoint_star x.1) (N.isAdjoint_star x.2)⟩
    change (star d).val = diagOp M N (star x.1).val (star x.2).val
    exact ((sumModule M N).isAdjoint_star d).unique
      (diagOp_isAdjoint M N (M.isAdjoint_star x.1) (N.isAdjoint_star x.2))

@[simp] theorem diagAdj_val (x : M.adjointable × N.adjointable) :
    (diagAdj M N x).val = diagOp M N x.1.val x.2.val := rfl

theorem norm_diagAdj_le_add (x : M.adjointable × N.adjointable) :
    ‖diagAdj M N x‖ ≤ ‖x.1‖ + ‖x.2‖ :=
  norm_diagOp_le M N x.1.val x.2.val

theorem norm_diagAdj_le_of_isSelfAdjoint {y : M.adjointable × N.adjointable}
    (hy : IsSelfAdjoint y) {s : ℝ} (h₁ : ‖y.1‖ ≤ s) (h₂ : ‖y.2‖ ≤ s) : ‖diagAdj M N y‖ ≤ s := by
  have hs : 0 ≤ s := (norm_nonneg _).trans h₁
  have hd : IsSelfAdjoint (diagAdj M N y) := by
    unfold IsSelfAdjoint
    rw [← map_star, hy.star_eq]
  have hk : ∀ k : ℕ, ‖diagAdj M N y‖ ^ 2 ^ k ≤ 2 * s ^ 2 ^ k := by
    intro k
    have hp : 0 < 2 ^ k := pow_pos two_pos k
    rw [← hd.norm_pow_two_pow, ← map_pow]
    refine (norm_diagAdj_le_add M N _).trans ?_
    rw [Prod.pow_fst, Prod.pow_snd, two_mul]
    exact add_le_add ((norm_pow_le' _ hp).trans (pow_le_pow_left₀ (norm_nonneg _) h₁ _))
      ((norm_pow_le' _ hp).trans (pow_le_pow_left₀ (norm_nonneg _) h₂ _))
  by_contra hlt
  have hlt' : s < ‖diagAdj M N y‖ := lt_of_not_ge hlt
  rcases hs.eq_or_lt with h0 | h0
  · have h := hk 0
    rw [pow_zero, pow_one, pow_one, ← h0, mul_zero] at h
    rw [← h0] at hlt'
    linarith
  · set q := ‖diagAdj M N y‖ / s with hq
    have hq1 : 1 < q := by rw [hq, one_lt_div h0]; exact hlt'
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (q - 1)) (one_lt_two : (1 : ℝ) < 2)
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ q - 1 by linarith) (2 ^ n)
    have hkn := hk n
    have hqpow : q ^ 2 ^ n ≤ 2 := by
      rw [hq, div_pow, div_le_iff₀ (pow_pos h0 _)]
      exact hkn
    have hpos : 0 < q - 1 := by linarith
    have : (2 : ℝ) ^ n * (q - 1) > 1 := by
      rw [div_lt_iff₀ hpos] at hn
      linarith
    rw [add_sub_cancel] at hb
    push_cast at hb
    linarith

theorem norm_diagAdj_le (x : M.adjointable × N.adjointable) {r : ℝ} (h₁ : ‖x.1‖ ≤ r)
    (h₂ : ‖x.2‖ ≤ r) : ‖diagAdj M N x‖ ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h₁
  have hy : IsSelfAdjoint (star x * x) := IsSelfAdjoint.star_mul_self x
  have hb := norm_diagAdj_le_of_isSelfAdjoint M N hy (s := r ^ 2)
    (by
      change ‖star x.1 * x.1‖ ≤ r ^ 2
      rw [CStarRing.norm_star_mul_self, ← pow_two]
      exact pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    (by
      change ‖star x.2 * x.2‖ ≤ r ^ 2
      rw [CStarRing.norm_star_mul_self, ← pow_two]
      exact pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
  rw [map_mul, map_star, CStarRing.norm_star_mul_self, ← pow_two] at hb
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero).mp hb

theorem diagOp_rankOne_left (x y : M.V) :
    diagOp M N (M.rankOne x y) 0 = (sumModule M N).rankOne (sumMk M N x 0) (sumMk M N y 0) := by
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change M.right (M.inner y z.1) x = M.right (M.inner y z.1 + N.inner 0 z.2) x
    rw [N.inner_zero_left, add_zero]
  · change (0 : N.V) = N.right (M.inner y z.1 + N.inner 0 z.2) 0
    rw [map_zero]

theorem diagOp_rankOne_right (x y : N.V) :
    diagOp M N 0 (N.rankOne x y) = (sumModule M N).rankOne (sumMk M N 0 x) (sumMk M N 0 y) := by
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change (0 : M.V) = M.right (M.inner 0 z.1 + N.inner y z.2) 0
    rw [map_zero]
  · change N.right (N.inner y z.2) x = N.right (M.inner 0 z.1 + N.inner y z.2) x
    rw [M.inner_zero_left, zero_add]

theorem diagOp_mem_compact {S : M.V →L[𝕜] M.V} {T : N.V →L[𝕜] N.V} (hS : S ∈ M.compactOperators)
    (hT : T ∈ N.compactOperators) : diagOp M N S T ∈ (sumModule M N).compactOperators := by
  let d₁ := (diagOpCLM M N).comp (ContinuousLinearMap.inl 𝕜 (M.V →L[𝕜] M.V) (N.V →L[𝕜] N.V))
  let d₂ := (diagOpCLM M N).comp (ContinuousLinearMap.inr 𝕜 (M.V →L[𝕜] M.V) (N.V →L[𝕜] N.V))
  have h₁ := M.mapsTo_compact (sumModule M N) d₁ (fun x y => by
    change diagOp M N (M.rankOne x y) 0 ∈ (sumModule M N).compactOperators
    rw [diagOp_rankOne_left]
    exact (sumModule M N).rankOne_mem_compact _ _) hS
  have h₂ := N.mapsTo_compact (sumModule M N) d₂ (fun x y => by
    change diagOp M N 0 (N.rankOne x y) ∈ (sumModule M N).compactOperators
    rw [diagOp_rankOne_right]
    exact (sumModule M N).rankOne_mem_compact _ _) hT
  have h : d₁ S + d₂ T = diagOp M N S T := by
    change diagOpCLM M N (S, 0) + diagOpCLM M N (0, T) = diagOpCLM M N (S, T)
    rw [← map_add]
    exact congrArg (diagOpCLM M N) (Prod.ext (add_zero _) (zero_add _))
  exact h ▸ (sumModule M N).compactOperators.add_mem h₁ h₂

def swapAdj : (sumModule M M).adjointable := by
  let f : SumSpace M M →L[𝕜] SumSpace M M := (prodToSum M M).comp
    (((ContinuousLinearMap.snd 𝕜 M.V M.V).prod (ContinuousLinearMap.fst 𝕜 M.V M.V)).comp
      (sumToProd M M))
  refine ⟨f, f, fun z w => ?_⟩
  change M.inner z.2 w.1 + M.inner z.1 w.2 = M.inner z.1 w.2 + M.inner z.2 w.1
  exact add_comm _ _

theorem swapAdj_apply (z : SumSpace M M) : (swapAdj M).val z = sumMk M M z.2 z.1 := rfl

theorem swapAdj_star : star (swapAdj M) = swapAdj M := by
  apply Subtype.ext
  exact ((sumModule M M).isAdjoint_star (swapAdj M)).unique (by
    intro z w
    change M.inner z.2 w.1 + M.inner z.1 w.2 = M.inner z.1 w.2 + M.inner z.2 w.1
    exact add_comm _ _)

theorem swapAdj_square : swapAdj M * swapAdj M = 1 := by
  apply Subtype.ext
  exact ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl

end Normed

section Equivariant


variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {B : Type*} [NonUnitalNormedRing B]
  [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] {β : IsometricAction 𝕜 G B}
  (E F : EquivariantHilbertModule β)

def sumActLinear (g : G) : SumSpace E.hilbert F.hilbert →ₗ[𝕜] SumSpace E.hilbert F.hilbert where
  toFun z := sumMk E.hilbert F.hilbert (E.act g z.1) (F.act g z.2)
  map_add' z w := SumSpace.ext (map_add (E.act g) z.1 w.1) (map_add (F.act g) z.2 w.2)
  map_smul' r z := SumSpace.ext (map_smul (E.act g) r z.1) (map_smul (F.act g) r z.2)

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem sumAct_inner (g : G) (z w : SumSpace E.hilbert F.hilbert) :
    sumInner E.hilbert F.hilbert (sumActLinear E F g z) (sumActLinear E F g w) =
      β g (sumInner E.hilbert F.hilbert z w) := by
  change E.hilbert.inner (E.act g z.1) (E.act g w.1) + F.hilbert.inner (F.act g z.2) (F.act g w.2) = _
  rw [E.act_inner, F.act_inner, sumInner, map_add]

def sumAct (g : G) : SumSpace E.hilbert F.hilbert ≃ₗᵢ[𝕜] SumSpace E.hilbert F.hilbert where
  toFun := sumActLinear E F g
  invFun := sumActLinear E F g⁻¹
  left_inv z := SumSpace.ext (by
      change E.act g⁻¹ (E.act g z.1) = z.1
      rw [← E.act_mul, inv_mul_cancel, E.act_one])
    (by
      change F.act g⁻¹ (F.act g z.2) = z.2
      rw [← F.act_mul, inv_mul_cancel, F.act_one])
  right_inv z := SumSpace.ext (E.act_inv g z.1) (F.act_inv g z.2)
  map_add' := (sumActLinear E F g).map_add
  map_smul' := (sumActLinear E F g).map_smul
  norm_map' z := by
    change Real.sqrt ‖sumInner E.hilbert F.hilbert (sumActLinear E F g z) (sumActLinear E F g z)‖ =
      Real.sqrt ‖sumInner E.hilbert F.hilbert z z‖
    rw [sumAct_inner, β.norm_apply]

abbrev sumEquivariant : EquivariantHilbertModule β where
  hilbert := sumModule E.hilbert F.hilbert
  act := sumAct E F
  act_one z := SumSpace.ext (E.act_one z.1) (F.act_one z.2)
  act_mul g h z := SumSpace.ext (E.act_mul g h z.1) (F.act_mul g h z.2)
  act_right g z b := SumSpace.ext (E.act_right g z.1 b) (F.act_right g z.2 b)
  act_inner g z w := sumAct_inner E F g z w

theorem sumEquivariant_translateMap_diagOp (g : G) (S : E.hilbert.V →L[𝕜] E.hilbert.V)
    (T : F.hilbert.V →L[𝕜] F.hilbert.V) :
    (sumEquivariant E F).translateMap g (diagOp E.hilbert F.hilbert S T) =
      diagOp E.hilbert F.hilbert (E.translateMap g S) (F.translateMap g T) :=
  ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl

end Equivariant

end Bost.KK.Group
