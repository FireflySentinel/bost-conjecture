import Bost.An.Conn.Point

/-! # Bounds on directional derivatives of the final evaluation -/
open MeasureTheory Filter
noncomputable section
namespace Bost.An.Cn.Var
variable {a : Axis} {g h : Field} {v : Path} {s B C : ℝ}

def BoundD (a : Axis) (v : Path) (s : ℝ) (g : Field) (B : ℝ) :=
  ∃ y, Has a g v s y ∧ |y| ≤ B

theorem BoundD.le (hg : BoundD a v s g B) : |D a g v s| ≤ B := by
  obtain ⟨y,hy,hb⟩ := hg
  rwa [hy.eq]

theorem BoundD.mono (hg : BoundD a v s g B) (he : B ≤ C) : BoundD a v s g C := by
  obtain ⟨y,hy,hb⟩ := hg
  exact ⟨y,hy,hb.trans he⟩

theorem BoundD.add (hg : BoundD a v s g B) (hh : BoundD a v s h C) :
    BoundD a v s (fun v s => g v s + h v s) (B+C) := by
  obtain ⟨x,hx,hb⟩ := hg
  obtain ⟨y,hy,hc⟩ := hh
  exact ⟨_,hx.add hy,(abs_add_le _ _).trans (add_le_add hb hc)⟩

theorem BoundD.sub (hg : BoundD a v s g B) (hh : BoundD a v s h C) :
    BoundD a v s (fun v s => g v s - h v s) (B+C) := by
  obtain ⟨x,hx,hb⟩ := hg
  obtain ⟨y,hy,hc⟩ := hh
  exact ⟨_,hx.sub hy,(abs_sub _ _).trans (add_le_add hb hc)⟩

theorem BoundD.mul (hg : BoundD a v s g B) {c : ℝ} (hc : 0 ≤ c) :
    BoundD a v s (fun v s => c * g v s) (c*B) := by
  obtain ⟨x,hx,hb⟩ := hg
  exact ⟨_,hx.const_mul c, by rw [abs_mul,abs_of_nonneg hc]; gcongr⟩

theorem BoundD.sum {ι : Type} {T : Finset ι} {G : ι → Field} {D : ι → ℝ}
    (h : ∀ i ∈ T, BoundD a v s (G i) (D i)) :
    BoundD a v s (fun v s => ∑ i ∈ T, G i v s) (∑ i ∈ T, D i) := by
  classical
  unfold BoundD at h
  choose! y hy hB using h
  exact ⟨_,Has.sum (f := G) hy,(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hB)⟩

end Bost.An.Cn.Var

namespace Bost.An.Cn.Par
open Var
variable {H : Type} [Group H] {b : ℤ → H} {v : Path}
  {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}

def pointC (p : Par L f) := (jetC*p.B)^2 * ((f.δs/2)⁻¹)^6

theorem pointC_nonneg (p : Par L f) : 0 ≤ p.pointC := by unfold pointC; positivity

theorem control_cF (p : Par L f) : Control 3 p.B p.cF.Y :=
  fun P hp js hj => p.cf.deriv_bound P hp js (by omega)

namespace Adm
theorem point_bound (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ)
    (l m : List Axis) (hl : l.length ≤ 3) (hm : m.length ≤ 3) :
    |point p.cF (p.E n (p.lev n)) b l m v s| ≤ p.pointC := by
  refine (bil_bound p.cF diagK diagK_abs hb hv (zero_le_one.trans p.B_ge)
    p.control_cF hn _ s l m hl hm _).trans ?_
  unfold pointC
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (pow_le_pow_right₀ (hn.inv_ge le_rfl) (show l.length + m.length ≤ 6 by omega)).trans
    (pow_le_pow_left₀ (zero_le_one.trans (hn.inv_ge le_rfl)) hn.inv_last _)

theorem point_deriv (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ) (a : Axis)
    (l m : List Axis) (hl : l.length ≤ 2) (hm : m.length ≤ 2) :
    BoundD a v s (point p.cF (p.E n (p.lev n)) b l m) (p.pointC+p.pointC) := by
  refine ⟨_,point_has p.cF hb (hn.E_smooth _) l m a v s,(abs_add_le _ _).trans ?_⟩
  exact add_le_add (hn.point_bound hb hv s _ _ (by simp only [List.length_cons]; omega) (by omega))
    (hn.point_bound hb hv s _ _ (by omega) (by simp only [List.length_cons]; omega))

theorem ptCurv_deriv (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ) (a c e : Axis) :
    BoundD a v s (ptCurv p.cF (p.E n (p.lev n)) b c e) (4*p.pointC) := by
  exact ((hn.point_deriv hb hv s a [none,c] [e] (by simp) (by simp)).sub
    (hn.point_deriv hb hv s a [none,e] [c] (by simp) (by simp))).mono (by linarith)

theorem ptCurv_bound (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ) (c e : Axis) :
    |ptCurv p.cF (p.E n (p.lev n)) b c e v s| ≤ 2*p.pointC :=
  (abs_sub _ _).trans ((add_le_add
    (hn.point_bound hb hv s [none,c] [e] (by simp) (by simp))
    (hn.point_bound hb hv s [none,e] [c] (by simp) (by simp))).trans (by linarith))

theorem cen_bound (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ) (i : ℤ) :
    |cen p.cF (p.E n (p.lev n)) v b s i| ≤ p.pointC := by
  rw [cen_eq p.cF hb (hn.E_smooth _)]
  exact hn.point_bound hb hv s _ _ (by simp) (by simp)

end Adm
end Bost.An.Cn.Par
