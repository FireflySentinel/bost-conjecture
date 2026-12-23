module

public import Definitions.Analytic.HilbertModule

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bost.Analytic

universe u v w

namespace HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace 𝕜 B] (M : HilbertModule 𝕜 B)

@[simp] theorem inner_zero_right (x : M.V) : M.inner x 0 = 0 := by
  have h := M.inner_smul 0 x (0 : M.V)
  simpa only [zero_smul] using h

@[simp] theorem inner_zero_left (x : M.V) : M.inner 0 x = 0 := by
  rw [← M.inner_star, M.inner_zero_right, star_zero]

theorem inner_add_left (x y z : M.V) : M.inner (x + y) z = M.inner x z + M.inner y z := by
  rw [← M.inner_star, M.inner_add, star_add, M.inner_star, M.inner_star]

@[simp] theorem inner_sub_right (x y z : M.V) : M.inner x (y - z) = M.inner x y - M.inner x z :=
  map_sub (M.innerLinear x) y z

theorem inner_right_left (x y : M.V) (b : B) : M.inner (M.right b x) y = star b * M.inner x y := by
  rw [← M.inner_star, M.inner_right, star_mul, M.inner_star]

theorem inner_smul_left [StarModule 𝕜 B] (r : 𝕜) (x y : M.V) :
    M.inner (r • x) y = star r • M.inner x y := by
  rw [← M.inner_star, M.inner_smul, star_smul, M.inner_star]

theorem eq_of_inner_eq {y z : M.V} (h : ∀ x, M.inner x y = M.inner x z) : y = z := by
  have hzero : M.inner (y - z) (y - z) = 0 := by rw [M.inner_sub_right, h, sub_self]
  have hs : ‖y - z‖ ^ 2 = 0 := by rw [← M.inner_norm, hzero, norm_zero]
  have hn : ‖y - z‖ * ‖y - z‖ = 0 := by simpa only [pow_two] using hs
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hn).elim id id))

variable {M}

theorem IsAdjoint.symm {T S : M.V →L[𝕜] M.V} (h : M.IsAdjoint T S) : M.IsAdjoint S T := by
  intro x y
  simpa only [M.inner_star] using congrArg star (h y x).symm

theorem IsAdjoint.unique {T S R : M.V →L[𝕜] M.V} (h : M.IsAdjoint T S)
    (k : M.IsAdjoint T R) : S = R := by
  ext y
  exact M.eq_of_inner_eq fun x => (h x y).symm.trans (k x y)

theorem IsAdjoint.add {T T' S S' : M.V →L[𝕜] M.V} (h : M.IsAdjoint T S)
    (k : M.IsAdjoint T' S') : M.IsAdjoint (T + T') (S + S') := by
  intro x y
  simp only [add_apply, M.inner_add_left, M.inner_add, h x y, k x y]

theorem IsAdjoint.mul {T T' S S' : M.V →L[𝕜] M.V} (h : M.IsAdjoint T S)
    (k : M.IsAdjoint T' S') : M.IsAdjoint (T * T') (S' * S) := by
  intro x y
  exact (h (T' x) y).trans (k x (S y))

theorem IsAdjoint.rightLinear {T S : M.V →L[𝕜] M.V} (h : M.IsAdjoint T S) (x : M.V) (b : B) :
    T (M.right b x) = M.right b (T x) := by
  apply M.eq_of_inner_eq
  intro y
  rw [← h.symm y (M.right b x), M.inner_right, h.symm, M.inner_right]

theorem IsAdjoint.norm_mul_self_le {T S : M.V →L[𝕜] M.V} (h : M.IsAdjoint T S) :
    ‖T‖ ^ 2 ≤ ‖S * T‖ := by
  have hb (x : M.V) : ‖T x‖ ^ 2 ≤ ‖S * T‖ * ‖x‖ ^ 2 := by
    calc
      ‖T x‖ ^ 2 = ‖M.inner x ((S * T) x)‖ := by
        rw [← M.inner_norm]
        exact congrArg norm (h x (T x))
      _ ≤ ‖x‖ * ‖(S * T) x‖ := M.inner_bound _ _
      _ ≤ ‖x‖ * (‖S * T‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((S * T).le_opNorm x) (norm_nonneg _)
      _ = ‖S * T‖ * ‖x‖ ^ 2 := by ring
  have hop : ‖T‖ ≤ Real.sqrt ‖S * T‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    simpa only [mul_pow, Real.sq_sqrt (norm_nonneg _)] using hb x
  calc
    ‖T‖ ^ 2 ≤ (Real.sqrt ‖S * T‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = ‖S * T‖ := Real.sq_sqrt (norm_nonneg _)

variable (M)

variable [StarModule 𝕜 B]

theorem isAdjoint_adjointVal (T : M.adjointable) : M.IsAdjoint T.val (M.adjointVal T) :=
  T.property.choose_spec

@[simp] theorem isAdjoint_star (T : M.adjointable) : M.IsAdjoint T.val (star T).val :=
  M.isAdjoint_adjointVal T

instance : CStarRing M.adjointable where
  norm_mul_self_le T := by
    change ‖T.val‖ * ‖T.val‖ ≤ ‖(star T).val * T.val‖
    simpa only [pow_two] using (M.isAdjoint_star T).norm_mul_self_le

instance adjointableNormedStarGroup : NormedStarGroup M.adjointable :=
  CStarRing.to_normedStarGroup

instance adjointableContinuousStar : ContinuousStar M.adjointable :=
  NormedStarGroup.to_continuousStar

end HilbertModule

end Bost.Analytic
