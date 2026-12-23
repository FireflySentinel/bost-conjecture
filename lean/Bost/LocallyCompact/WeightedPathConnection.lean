module

public import Bost.An.Ops.Transport
public import Bost.An.Scalar.Differential

@[expose] public section

noncomputable section
open scoped ContDiff

namespace Bost.An.Conn

variable {G : Type*} [Group G] {J : Type*} [Fintype J]

def weighted (C : J → Conn G) (w : J → ℝ) : Conn G where
  a v b s i := ∑ j, w j * (C j).a v b s i
  jump v b s i hi := by simp [fun j => (C j).jump v b s i hi]
  irrel v v' b s i h := by simp_rw [fun j => (C j).irrel v v' b s i h]
  smooth b hb S v i := ContDiff.sum fun j _ => contDiff_const.mul ((C j).smooth b hb S v i)
  time v b s i c hb := by simp_rw [fun j => (C j).time v b s i c hb]
  left v b s i g := by simp_rw [fun j => (C j).left v b s i g]
  shift v b s i m := by simp_rw [fun j => (C j).shift v b s i m]
  face_lt v b s k c i hb hi := by simp_rw [fun j => (C j).face_lt v b s k c i hb hi]
  face_eq v b s k c hb := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add,fun j => (C j).face_eq v b s k c hb]
  face_gt v b s k c i hb hi := by simp_rw [fun j => (C j).face_gt v b s k c i hb hi]
  window v b s i hb hv hi := by simp [fun j => (C j).window v b s i hb hv hi]
  loc v v' b b' s j₀ j₁ hb hb' hv hv' h₀ h₀' h₁ h₁' ht hl i hi₀ hi₁ := by
    simp_rw [fun j => (C j).loc v v' b b' s j₀ j₁ hb hb' hv hv' h₀ h₀' h₁ h₁' ht hl i hi₀ hi₁]

theorem theta_weighted (C : J → Conn G) (w : J → ℝ) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) :
    (weighted C w).theta v b s = ∑ j, w j * (C j).theta v b s := by
  simp_rw [Conn.theta_eq _ hb]
  change -(∑ i ∈ hb.toFinset, ∑ j, w j*(C j).a v b s i) = ∑ j, w j*-(∑ i ∈ hb.toFinset, (C j).a v b s i)
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  simp_rw [mul_neg,Finset.mul_sum]

theorem pd_weighted (C : J → Conn G) (w : J → ℝ) {b : ℤ → G} (hb : Tame b)
    (v : ℤ → ℝ) (s : ℝ) (i k : ℤ) :
    Conn.pd (fun v => (weighted C w).a v b s k) i v =
      ∑ j, w j*Conn.pd (fun v => (C j).a v b s k) i v := by
  classical
  have hu (t : ℝ) : Function.update v i t = Function.updateFinset v {i} (fun _ => t) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [Function.updateFinset]
    · simp [Function.updateFinset,hj]
  have hd (j : J) : DifferentiableAt ℝ (fun t => (C j).a (Function.update v i t) b s k) (v i) := by
    simp_rw [hu]
    have harg : ContDiff ℝ ∞ (fun t : ℝ => ((fun _ : (↑({i} : Finset ℤ)) => t),s)) :=
      (contDiff_pi.mpr (fun _ => contDiff_id)).prodMk contDiff_const
    have hh := ((C j).smooth b hb {i} v k).comp harg
    exact hh.differentiable (by simp) (v i)
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hd j).hasDerivAt.const_mul (w j)
  exact h.deriv

theorem curvature_weighted (C : J → Conn G) (w : J → ℝ) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ)
    (s : ℝ) (i k : ℤ) :
    (weighted C w).M v b s i k = ∑ j, w j*(C j).M v b s i k := by
  simp_rw [Conn.M,pd_weighted C w hb, mul_sub,Finset.sum_sub_distrib]

theorem continuous_theta (C : Conn G) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) :
    Continuous fun s => C.theta v b s := by
  have h := (C.theta_joint hb v 0).continuous.comp
    (continuous_const.prodMk continuous_id : Continuous fun s : ℝ => (v 0,s))
  simpa only [Function.comp_def, Function.update_eq_self] using h

theorem beta_weighted (C : J → Conn G) (w : J → ℝ) {b : ℤ → G} (hb : Tame b)
    (v : ℤ → ℝ) (s : ℝ) (i : ℤ) :
    (weighted C w).beta v b s i = ∑ j, w j * (C j).beta v b s i := by
  simp_rw [Scalar.beta_fin _ hb,curvature_weighted C w hb]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  simp_rw [mul_neg,Finset.mul_sum]

private theorem pd_weighted_sum (f : J → (ℤ → ℝ) → ℝ) (w : J → ℝ) (i : ℤ) (v : ℤ → ℝ)
    (hf : ∀ j, DifferentiableAt ℝ (fun t => f j (Function.update v i t)) (v i)) :
    Conn.pd (fun v => ∑ j, w j*f j v) i v = ∑ j, w j*Conn.pd (f j) i v :=
  (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hf j).hasDerivAt.const_mul (w j)).deriv

theorem pd_curvature_weighted (C : J → Conn G) (w : J → ℝ) {b : ℤ → G} (hb : Tame b)
    (v : ℤ → ℝ) (s : ℝ) (i k l : ℤ) :
    Conn.pd (fun v => (weighted C w).M v b s i k) l v =
      ∑ j, w j*Conn.pd (fun v => (C j).M v b s i k) l v := by
  simp_rw [curvature_weighted C w hb]
  refine pd_weighted_sum _ _ _ _ fun j => ?_
  have hc : ContDiff ℝ ∞ (fun t => ((C j).M (Function.update v l t) b s i k)) :=
    (((Scalar.smooth_pd (C j) hb v l i k).sub (Scalar.smooth_pd (C j) hb v l k i)).comp
      (contDiff_id.prodMk (contDiff_const (c := s))))
  exact hc.differentiable (by simp) (v l)

theorem pd_beta_weighted (C : J → Conn G) (w : J → ℝ) {b : ℤ → G} (hb : Tame b)
    (v : ℤ → ℝ) (s : ℝ) (i l : ℤ) :
    Conn.pd (fun v => (weighted C w).beta v b s i) l v =
      ∑ j, w j*Conn.pd (fun v => (C j).beta v b s i) l v := by
  simp_rw [beta_weighted C w hb]
  refine pd_weighted_sum _ _ _ _ fun j => ?_
  have hc := (Scalar.smooth_beta (C j) hb v l i).comp (contDiff_id.prodMk (contDiff_const (c := s)))
  exact hc.differentiable (by simp) (v l)

theorem weighted_auxiliary_le (C : J → Conn G) (w U : J → ℝ) {b : ℤ → G} (hb : Tame b)
    (v : ℤ → ℝ) (s : ℝ) (i k l : ℤ)
    (h : ∀ j, |(C j).a v b s i| ≤ U j ∧
      |Conn.pd (fun v => (C j).M v b s i k) l v| ≤ 4*U j ∧
      |Conn.pd (fun v => (C j).beta v b s i) l v| ≤ 4*U j) :
    |(weighted C w).a v b s i| ≤ ∑ j, |w j| *U j ∧
      |Conn.pd (fun v => (weighted C w).M v b s i k) l v| ≤ 4*∑ j, |w j| *U j ∧
      |Conn.pd (fun v => (weighted C w).beta v b s i) l v| ≤ 4*∑ j, |w j| *U j := by
  rw [pd_curvature_weighted C w hb,pd_beta_weighted C w hb]
  have hsum (f : J → ℝ) (R : ℝ) (hf : ∀ j, |f j| ≤ R*U j) :
      |(∑ j, w j*f j)| ≤ R*∑ j, |w j| *U j := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul,mul_left_comm R]
    exact mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
  refine ⟨?_,hsum _ 4 (fun j => (h j).2.1),hsum _ 4 (fun j => (h j).2.2)⟩
  change |(∑ j, w j * (C j).a v b s i)| ≤ _
  simpa only [one_mul] using hsum _ 1 (fun j => by simpa only [one_mul] using (h j).1)

end Bost.An.Conn
