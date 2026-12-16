import Bost.An.Scalar.Kernel

/-!
# Deformation from the zero connection
-/

open scoped ContDiff unitInterval
noncomputable section
namespace Bost.An
variable {H : Type} [Group H]

namespace Conn

def scale (C : Conn H) (t : ℝ) : Conn H where
  a v b s i := t * C.a v b s i
  jump v b s i hi := by rw [C.jump v b s i hi,mul_zero]
  irrel v v' b s i h := congrArg _ (C.irrel v v' b s i h)
  smooth b hb D v i := contDiff_const.mul (C.smooth b hb D v i)
  time v b s i c hb := congrArg _ (C.time v b s i c hb)
  left v b s i g := congrArg _ (C.left v b s i g)
  shift v b s i m := congrArg _ (C.shift v b s i m)
  face_lt v b s k c i hb hi := congrArg _ (C.face_lt v b s k c i hb hi)
  face_eq v b s k c hb := by rw [← mul_add,C.face_eq v b s k c hb]
  face_gt v b s k c i hb hi := congrArg _ (C.face_gt v b s k c i hb hi)
  window v b s i hb hv hi := by rw [C.window v b s i hb hv hi,mul_zero]
  loc v v' b b' s j k hb hb' hv hv' hj hj' hk hk' he he' i hi hi' :=
    congrArg _ (C.loc v v' b b' s j k hb hb' hv hv' hj hj' hk hk' he he' i hi hi')

variable (C : Conn H) (t : ℝ)
@[simp] theorem scale_a (v b s i) : (C.scale t).a v b s i = t * C.a v b s i := rfl

@[simp] theorem scale_one : C.scale 1 = C := by
  have h : (fun v b s i => 1 * C.a v b s i) = C.a := by simp
  unfold scale
  congr

theorem scale_flat : Kernel.Flat (C.scale 0) := fun _ _ _ _ => zero_mul _

theorem pd_const_mul (f : (ℤ → ℝ) → ℝ) (i : ℤ) (v : ℤ → ℝ) :
    pd (fun w => t * f w) i v = t * pd f i v := deriv_const_mul_field _

@[simp] theorem scale_M (v b s i j) :
    (C.scale t).M v b s i j = t * C.M v b s i j := by
  simp only [M,scale_a,pd_const_mul,mul_sub]

@[simp] theorem scale_beta (v b s i) : (C.scale t).beta v b s i = t * C.beta v b s i := by
  simp only [beta,scale_M,mul_neg,mul_finsum]

@[simp] theorem scale_theta (v b s) : (C.scale t).theta v b s = t * C.theta v b s := by
  simp only [theta,scale_a,mul_neg,mul_finsum]

@[simp] theorem scale_logZ (b l r v) : (C.scale t).logZ b l r v = t * C.logZ b l r v := by
  simp only [logZ,scale_theta,intervalIntegral.integral_const_mul]

theorem scale_two (v b s) : Gr.twoForm ((C.scale t).M v b s) = t • Gr.twoForm (C.M v b s) := by
  rw [← Gr.twoForm_smul]
  congr 1
  funext i j
  exact C.scale_M _ _ _ _ _ _

theorem scale_prod (v b) (ss : List ℝ) :
    (ss.map fun s => Gr.twoForm ((C.scale t).M v b s)).prod =
    t^ss.length • (ss.map fun s => Gr.twoForm (C.M v b s)).prod := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [List.map_cons,List.prod_cons,ih,List.length_cons,pow_succ',List.map_cons,
      List.prod_cons,C.scale_two,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem scale_prod_le (τ : I) (v b) (ss : List ℝ) (J : Finset ℤ) :
    |(ss.map fun s => Gr.twoForm ((C.scale τ).M v b s)).prod J| ≤
    |(ss.map fun s => Gr.twoForm (C.M v b s)).prod J| := by
  rw [scale_prod,Gr.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (pow_nonneg τ.2.1 _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ τ.2.1 τ.2.2)

end Conn

namespace Scalar

theorem unit_mul_le {x : ℝ} (τ : I) : |(τ:ℝ)*x| ≤ |x| := by
  rw [abs_mul,abs_of_nonneg τ.2.1]
  exact mul_le_of_le_one_left (abs_nonneg _) τ.2.2

theorem cut_bound : ∃ U : ℝ, 1 ≤ U ∧ ∀ t, 2 * |deriv Kernel.cut t| ≤ U := by
  obtain ⟨U,hU⟩ := (isCompact_Icc (a := (2:ℝ)) (b := 3)).exists_bound_of_continuousOn
    (Kernel.cut_smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max 1 (2*U), le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (2:ℝ) 3
  · rw [← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hU t ht) (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_right _ _)
  · rw [Kernel.cut_deriv_zero (by simp [Set.mem_Icc] at ht; by_cases h : t < 2
                                  · exact Or.inl h
                                  · exact Or.inr (ht (not_lt.mp h))),abs_zero,mul_zero]
    exact zero_le_one.trans (le_max_left _ _)

end Scalar
end Bost.An
