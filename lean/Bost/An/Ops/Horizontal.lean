import Bost.An.Ops.Diagonal

/-! # Horizontality of the connection, curvature and segment kernels -/
noncomputable section
namespace Bost.An.Conn
open Gr
variable {H : Type} [Group H] (C : Conn H) {b : ℤ → H} (hb : Tame b)
variable {S : Finset ℤ}

theorem slide_a (hs : hb.toFinset ⊆ S) (v : ℤ → ℝ) (s t : ℝ) (i : ℤ) :
    C.a (slide S v t) b (s+t) i = C.a v b s i := by
  rw [← C.time v b s i t hb]
  exact C.irrel _ _ _ _ _ fun j hj => slide_mem v t (hs (hb.mem_toFinset.mpr hj))

theorem slide_theta (hs : hb.toFinset ⊆ S) (v : ℤ → ℝ) (s t : ℝ) :
    C.theta (slide S v t) b (s+t) = C.theta v b s := by
  simp only [theta,C.slide_a hb hs]

theorem slide_logZ (hs : hb.toFinset ⊆ S) {l r : ℤ} (hl : l ∈ S) (hr : r ∈ S)
    (v : ℤ → ℝ) (t : ℝ) : C.logZ b l r (slide S v t) = C.logZ b l r v := by
  rw [logZ,slide_mem _ _ hl,slide_mem _ _ hr,← intervalIntegral.integral_comp_add_right]
  simp only [C.slide_theta hb hs,logZ]

theorem slide_form (hs : hb.toFinset ⊆ S) {l : ℤ} (hl : l ∈ S) (v : ℤ → ℝ) (t : ℝ) :
    C.form b l (slide S v t) = C.form b l v := by
  unfold form
  congr 1
  funext i
  rw [endpoint,slide_mem _ _ hl,C.slide_a hb hs,C.slide_theta hb hs,endpoint]

theorem interior_form (hs : hb.toFinset ⊆ S) {l : ℤ} (hl : l ∈ S) (v : ℤ → ℝ) :
    interior S (C.form b l v) = 0 := by
  have he : ∑ i ∈ S, C.a v b (v l) i = ∑ i ∈ hb.toFinset, C.a v b (v l) i := by
    symm
    exact Finset.sum_subset hs fun i _ hi => C.jump _ _ _ _ (by_contra fun h =>
      hi (hb.mem_toFinset.mpr h))
  rw [form,interior_oneForm]
  simp only [endpoint,Finset.sum_add_distrib,Finset.sum_ite_eq,hl,ite_true,C.theta_eq hb,
    he,add_neg_cancel]
  ext I; simp [scalar_apply]

theorem interior_omega (hs : hb.toFinset ⊆ S) {l : ℤ} (hl : l ∈ S) (v : ℤ → ℝ) :
    interior S (C.omega b l v) = 0 :=
  interior_d ((C.gcd_form hb l).of_le (by simp)) S (C.interior_form hb hs hl) v
    (C.slide_form hb hs hl v)

theorem interior_y (hs : hb.toFinset ⊆ S) {l r : ℤ} (hl : l ∈ S) (hr : r ∈ S)
    (v : ℤ → ℝ) : interior S (C.y b l r v) = 0 := by
  rw [C.y_eq hb,map_sub,map_sub,C.interior_form hb hs hl,C.interior_form hb hs hr,
    interior_d (GCD.scalar ((C.cd_logZ hb l r).of_le (by simp))) S
      (fun _ => interior_scalar _ _) _ (fun t => congrArg scalar (C.slide_logZ hb hs hl hr v t)),
    sub_zero,sub_zero]

end Bost.An.Conn
