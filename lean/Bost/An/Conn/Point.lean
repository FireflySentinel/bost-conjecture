import Bost.An.Conn.Growth

/-! # Point evaluations of the centre field -/
open MeasureTheory Filter
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn.Var
variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ} {v : Path}
  {B : ℝ} {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}
  (F : SmoothField H)

theorem Has.sub {a : Axis} {g f : Field} {v : Path} {u y z : ℝ} (h : Has a g v u y)
    (k : Has a f v u z) : Has a (fun v u => g v u - f v u) v u (y - z) :=
  HasDerivAt.sub h k

theorem Has.const_mul {a : Axis} {g : Field} {v : Path} {u y : ℝ} (c : ℝ)
    (h : Has a g v u y) : Has a (fun v u => c * g v u) v u (c * y) :=
  HasDerivAt.const_mul c h

open Classical in
def diagK {Λ : Type} (i j : Λ) : ℝ := if i = j then 1 else 0

theorem diagK_abs {Λ : Type} (i j : Λ) : |diagK i j| ≤ 1 := by
  unfold diagK; split <;> norm_num

theorem pair_diag {Λ : Type} (X Y : Λ → ℝ) : pair diagK X Y = ∑ᶠ o, X o * Y o := by
  classical
  unfold pair
  refine finsum_congr fun i => ?_
  rw [finsum_eq_single _ i]
  · simp [diagK]
  · intro j hj; simp [diagK,Ne.symm hj]

def point (E : ℝ → ℝ) (b : ℤ → H) (l m : List Axis) (v : Path) (s : ℝ) :=
  bil F diagK E b l m v s (-(1/2),-(1/2))

theorem point_eq (E : ℝ → ℝ) (b : ℤ → H) (l m : List Axis) (v : Path) (s : ℝ) :
    point F E b l m v s = ∑ᶠ o, J F E b l v (s-1/2) o * J F E b m v (s-1/2) o := by
  simp only [point,bil,pair_diag,sub_eq_add_neg]

theorem point_has (hb : Tame b) (hc : ContDiff ℝ ∞ E) (l m : List Axis)
    (a : Axis) (v : Path) (s : ℝ) :
    Has a (point F E b l m) v s
      (point F E b (a::l) m v s + point F E b l (a::m) v s) := by
  have h := bil_shift F diagK hb hc l m a v s (base a v s) (-(1/2),-(1/2))
  rw [V_base,U_base] at h
  exact h

theorem point_fin (hb : Tame b) (E : ℝ → ℝ) :
    ∃ S : Finset F.Lab, ∀ l m v s, point F E b l m v s =
      ∑ o ∈ S, J F E b l v (s-1/2) o * J F E b m v (s-1/2) o := by
  obtain ⟨S,hS⟩ := J_labels F (E := E) hb
  refine ⟨S,fun l m v s => ?_⟩
  rw [point_eq]
  exact finsum_eq_sum_of_support_subset _ fun o ho =>
    Classical.byContradiction fun h => ho (by simp [hS l v _ o h])

def ptCurv (E : ℝ → ℝ) (b : ℤ → H) (a c : Axis) (v : Path) (s : ℝ) :=
  point F E b [none,a] [c] v s - point F E b [none,c] [a] v s

theorem cen_eq (hb : Tame b) (hc : ContDiff ℝ ∞ E) (v : Path) (s : ℝ) (i : ℤ) :
    cen F E v b s i = point F E b [none] [some i] v s := by
  rw [point_eq,J_time,J_cut F hb hc]; rfl

theorem cenM_eq (hb : Tame b) (hc : ContDiff ℝ ∞ E) (v : Path) (s : ℝ) (i j : ℤ) :
    cenM F E v b s i j = ptCurv F E b (some i) (some j) v s := by
  obtain ⟨S,hS⟩ := J_labels F (E := E) hb
  have ht (i j : ℤ) : (Function.support (fun o => J F E b [none,some i] v (s-1/2) o *
      J F E b [some j] v (s-1/2) o)).Finite :=
    S.finite_toSet.subset fun o ho => Classical.byContradiction fun h => ho (by simp [hS _ _ _ o h])
  rw [ptCurv,point_eq,point_eq,← finsum_sub_distrib (ht i j) (ht j i)]
  simp_rw [J_time_cut F hb hc,J_cut F hb hc]
  rfl

theorem cenM_sum (hb : Tame b) (hc : ContDiff ℝ ∞ E) (v : Path) (s : ℝ) (j : ℤ)
    (T : Finset ℤ) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) :
    ∑ i ∈ T, cenM F E v b s i j = -ptCurv F E b none (some j) v s := by
  obtain ⟨S,hS⟩ := point_fin F hb E
  simp_rw [cenM_eq F hb hc,ptCurv,hS,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    J_sum_time F hb hc v _ _ T hT,J_sum F hb hc v _ _ T hT]
  ring

end Bost.An.Cn.Var
