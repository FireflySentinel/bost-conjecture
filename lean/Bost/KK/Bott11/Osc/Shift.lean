module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace
open ContinuousLinearMap

namespace Bost.KK.Bott11.Osc

variable {I : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sq_sum_shift_le (τ : I → I) (hτ : Function.Injective τ) (w : I → ℝ) (C : ℝ)
    (hw : ∀ i, |w i| ≤ C) (x : lp (fun _ : I => ℝ) 2) (S : Finset I) :
    ∑ i ∈ S, ‖w i * x (τ i)‖ ^ (2 : ℝ≥0∞).toReal ≤ (C * ‖x‖) ^ (2 : ℝ≥0∞).toReal := by
  classical
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  simp only [h2, Real.rpow_two]
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x (S.image τ)
  simp only [h2, Real.rpow_two] at h
  rw [Finset.sum_image fun a _ b _ hab => hτ hab] at h
  calc
    ∑ i ∈ S, ‖w i * x (τ i)‖ ^ 2 ≤ ∑ i ∈ S, C ^ 2 * ‖x (τ i)‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, mul_pow, Real.norm_eq_abs (w i)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw i) 2) (sq_nonneg _)
    _ = C ^ 2 * ∑ i ∈ S, ‖x (τ i)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (C * ‖x‖) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

def lpShift (τ : I → I) (hτ : Function.Injective τ) (w : I → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ i, |w i| ≤ C) : lp (fun _ : I => ℝ) 2 →L[ℝ] lp (fun _ : I => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => w i * x (τ i), memℓp_gen' (sq_sum_shift_le τ hτ w C hw x)⟩
      map_add' := fun x y => lp.ext (funext fun i => mul_add (w i) (x (τ i)) (y (τ i)))
      map_smul' := fun r x => lp.ext (funext fun i => mul_left_comm (w i) r (x (τ i))) }
    C (fun x => lp.norm_le_of_forall_sum_le (p := 2) (by norm_num)
      (mul_nonneg hC (norm_nonneg _)) (sq_sum_shift_le τ hτ w C hw x))

def shift (b : HilbertBasis I ℝ E) (τ : I → I) (hτ : Function.Injective τ) (w : I → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C) : E →L[ℝ] E :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lpShift τ hτ w C hC hw).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem repr_shift (b : HilbertBasis I ℝ E) (τ : I → I) (hτ : Function.Injective τ) (w : I → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C) (x : E) (i : I) :
    b.repr (shift b τ hτ w C hC hw x) i = w i * b.repr x (τ i) := by
  change b.repr (b.repr.symm (lpShift τ hτ w C hC hw (b.repr x))) i = _
  rw [b.repr.apply_symm_apply]
  rfl

theorem repr_ext (b : HilbertBasis I ℝ E) {x y : E} (h : ∀ i, b.repr x i = b.repr y i) : x = y :=
  b.repr.injective (lp.ext (funext h))

theorem shift_basis (b : HilbertBasis I ℝ E) (τ : I → I) (hτ : Function.Involutive τ)
    (w : I → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C) (k : I) :
    shift b τ hτ.injective w C hC hw (b k) = w (τ k) • b (τ k) := by
  classical
  refine repr_ext b fun i => ?_
  rw [repr_shift, map_smul, b.repr_self, b.repr_self]
  change w i * lp.single (E := fun _ : I => ℝ) 2 k 1 (τ i) =
    w (τ k) * lp.single (E := fun _ : I => ℝ) 2 (τ k) 1 i
  by_cases h : i = τ k
  · subst h
    rw [hτ k, lp.single_apply_self, lp.single_apply_self]
  · have h' : τ i ≠ k := fun e => h (by rw [← e, hτ i])
    rw [lp.single_apply_ne _ _ _ h', lp.single_apply_ne _ _ _ h, mul_zero, mul_zero]

theorem repr_inner (b : HilbertBasis I ℝ E) (x y : E) :
    ⟪x, y⟫_ℝ = ∑' i, b.repr x i * b.repr y i := by
  rw [← b.repr.inner_map_map, lp.inner_eq_tsum]
  exact tsum_congr fun i => by rw [RCLike.inner_apply, conj_trivial, mul_comm]

theorem shift_selfAdjoint (b : HilbertBasis I ℝ E) (τ : I → I) (hτ : Function.Involutive τ)
    (w : I → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C) (hi : ∀ i, w (τ i) = w i) (x y : E) :
    ⟪shift b τ hτ.injective w C hC hw x, y⟫_ℝ = ⟪x, shift b τ hτ.injective w C hC hw y⟫_ℝ := by
  rw [repr_inner b, repr_inner b]
  simp only [repr_shift]
  rw [← (hτ.toPerm τ).tsum_eq fun i => b.repr x i * (w i * b.repr y (τ i))]
  refine tsum_congr fun i => ?_
  change w i * b.repr x (τ i) * b.repr y i = b.repr x (τ i) * (w (τ i) * b.repr y (τ (τ i)))
  rw [hi, hτ i]
  ring

theorem basis_isCompact_finiteDiag (b : HilbertBasis I ℝ E) (d : I → ℝ) (S : Finset I) :
    IsCompactOperator
      (∑ i ∈ S, d i • (innerSL ℝ (b i)).smulRight (b i) : E →L[ℝ] E) := by
  change _ ∈ compactOperator (RingHom.id ℝ) E E
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (b i))).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℝ (b i))

theorem repr_finiteDiag [DecidableEq I] (b : HilbertBasis I ℝ E) (d : I → ℝ) (S : Finset I)
    (x : E) (k : I) :
    b.repr ((∑ i ∈ S, d i • (innerSL ℝ (b i)).smulRight (b i) : E →L[ℝ] E) x) k =
      if k ∈ S then d k * b.repr x k else 0 := by
  have h : b.repr ((∑ i ∈ S, d i • (innerSL ℝ (b i)).smulRight (b i) : E →L[ℝ] E) x) k =
      ∑ i ∈ S, if k = i then d i * b.repr x i else 0 := by
    rw [b.repr_apply_apply, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪b k, d i • (⟪b i, x⟫_ℝ • b i)⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal k i, b.repr_apply_apply]
    split_ifs <;> ring
  rw [h, Finset.sum_ite_eq]

theorem diag_compact [CompleteSpace E] (b : HilbertBasis I ℝ E) (d : I → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ i, |d i| ≤ C) (h : ∀ ε > 0, {i | ε < |d i|}.Finite) :
    IsCompactOperator (shift b id Function.injective_id d C hC hd) := by
  classical
  apply isClosed_setOfPred_isCompactOperator.closure_eq.subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let S := (h (ε / 2) (half_pos hε)).toFinset
  refine ⟨_, basis_isCompact_finiteDiag b d S, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x => ?_)
    (half_lt_self hε)
  let T : E →L[ℝ] E := shift b id Function.injective_id d C hC hd -
    ∑ i ∈ S, d i • (innerSL ℝ (b i)).smulRight (b i)
  have hpt (k : I) : |b.repr (T x) k| ≤ ε / 2 * |b.repr x k| := by
    have e : b.repr (T x) k = d k * b.repr x k - (if k ∈ S then d k * b.repr x k else 0) := by
      change b.repr (shift b id Function.injective_id d C hC hd x -
        (∑ i ∈ S, d i • (innerSL ℝ (b i)).smulRight (b i) : E →L[ℝ] E) x) k = _
      rw [map_sub]
      change b.repr (shift b id Function.injective_id d C hC hd x) k -
        b.repr ((∑ i ∈ S, d i • (innerSL ℝ (b i)).smulRight (b i) : E →L[ℝ] E) x) k = _
      rw [repr_shift, repr_finiteDiag, id]
    rw [e]
    split_ifs with hk
    · rw [sub_self, abs_zero]
      positivity
    · rw [sub_zero, abs_mul]
      refine mul_le_mul_of_nonneg_right (le_of_not_gt fun hh => hk ?_) (abs_nonneg _)
      exact (Set.Finite.mem_toFinset _).2 hh
  change ‖T x‖ ≤ ε / 2 * ‖x‖
  rw [← b.repr.norm_map (T x), ← b.repr.norm_map x]
  refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (by positivity) fun t => ?_
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  have hx := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (b.repr x) t
  simp only [h2, Real.rpow_two] at hx ⊢
  calc
    ∑ k ∈ t, ‖b.repr (T x) k‖ ^ 2 ≤ ∑ k ∈ t, (ε / 2 * ‖b.repr x k‖) ^ 2 :=
      Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hpt k) 2
    _ = (ε / 2) ^ 2 * ∑ k ∈ t, ‖b.repr x k‖ ^ 2 := by simp only [mul_pow, Finset.mul_sum]
    _ ≤ (ε / 2 * ‖b.repr x‖) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

theorem shift_compact [CompleteSpace E] (b : HilbertBasis I ℝ E) (τ : I → I)
    (hτ : Function.Injective τ) (w : I → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C)
    (h : ∀ ε > 0, {i | ε < |w i|}.Finite) : IsCompactOperator (shift b τ hτ w C hC hw) := by
  have h1 : ∀ i : I, |(1 : ℝ)| ≤ 1 := fun _ => abs_one.le
  have e : shift b τ hτ w C hC hw = (shift b id Function.injective_id w C hC hw).comp
      (shift b τ hτ (fun _ => 1) 1 zero_le_one h1) := by
    refine ContinuousLinearMap.ext fun x => repr_ext b fun i => ?_
    rw [comp_apply, repr_shift, repr_shift, repr_shift, one_mul, id]
  rw [e]
  exact (diag_compact b w C hC hw h).comp_clm _

end Bost.KK.Bott11.Osc
