import Bost.An.Conn.Form

/-! # The contraction estimate at a single scale -/
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ} {v : ℤ → ℝ}
  {B d t : ℝ} {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}

def Par.ratio (p : Par L f) : ℝ := 2 + ∑ j ∈ Finset.range f.J, bs p.R f.J (j+1)

theorem Par.ratio_ge (p : Par L f) : 2 ≤ p.ratio :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => le_trans (by norm_num) (p.bs_step (j+1)).1)

theorem Par.Adm.ratio_le (hn : p.Adm n) (j : ℕ) : p.dl n (j+1) / p.dl n j ≤ p.ratio := by
  have h := hn.pos
  have hb : 1 ≤ bs p.R f.J j := le_trans (by norm_num) (p.bs_step j).1
  rw [Par.dl,Par.dl,div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0)]
  by_cases hj : j < f.J
  · refine (div_le_self (le_trans (by norm_num) (p.bs_step (j+1)).1) hb).trans ?_
    exact (Finset.single_le_sum (f := fun k => bs p.R f.J (k+1))
      (fun k _ => le_trans (by norm_num) (p.bs_step (k+1)).1)
      (Finset.mem_range.mpr hj)).trans (le_add_of_nonneg_left (by norm_num))
  · rw [bs,ite_eq_right hj,mul_div_cancel_right₀ _ (by linarith)]
    exact p.ratio_ge

theorem Par.Adm.E_deriv_out (hn : p.Adm n) (j : ℕ) {u : ℝ} (h : 2 * p.dl n j < |u|) :
    deriv (p.E n j) u = 0 := by
  have hE : Dist (p.E n j) (2 * p.dl n j) := cdf_dist hn.dl_pos hn.dl_step _
  rcases lt_abs.mp h with h|h
  · have he : p.E n j =ᶠ[𝓝 u] fun _ => (1:ℝ) :=
      (lt_mem_nhds h).mono fun x hx => hE.one x hx
    rw [he.deriv_eq,deriv_const]
  · have he : p.E n j =ᶠ[𝓝 u] fun _ => (0:ℝ) :=
      (gt_mem_nhds (show u < -(2 * p.dl n j) by linarith)).mono fun x hx => hE.zero x (le_of_lt hx)
    rw [he.deriv_eq,deriv_const]

namespace Var
variable (F : SmoothField H) (K : F.Lab → F.Lab → ℝ)

theorem form_sharp (hk : ∀ i j, |K i j| ≤ 1) (hb : Tame b) (hv : Monotone v)
    (hB : 0 ≤ B) (hF : Control 3 B F.Y) (hn : p.Adm n) (j : ℕ) (s : ℝ) (i : ℤ) :
    |form F K (p.E n j) b (p.dl n (j+1)) [none] [some i] v s| ≤
      16 * (jetC * B)^2 * p.ratio := by
  let q := p.dl n j
  let d := p.dl n (j+1)
  have hq : 0 < q := hn.dl_pos _
  have hd : 0 < d := hn.dl_pos _
  have hs (z : ℝ × ℝ) (hz : z.2 ∉ Icc (v i-s-2*q) (v i-s+2*q)) :
      kernel d z * bil F K (p.E n j) b [none] [some i] v s z = 0 := by
    have hh : 2*q < |s+z.2-v i| := by
      by_contra! he
      rw [abs_le] at he
      exact hz ⟨by linarith [he.1],by linarith [he.2]⟩
    simp [bil,J_cut F hb (hn.E_smooth j),pair,dY,hn.E_deriv_out j hh]
  have ht (z : ℝ × ℝ) (hz : z.1 ∉ Icc (z.2-2*d) (z.2+2*d)) : kernel d z = 0 := by
    have hh : 2*d ≤ |z.2-z.1| := by
      by_contra! he
      rw [abs_lt] at he
      exact hz ⟨by linarith [he.2],by linarith [he.1]⟩
    rw [kernel,U_supp hd hh,mul_zero]
  have he := kernel_box_bound hd (form_int F K hb (hn.E_smooth j) d [none] [some i] v s)
    (bil_bound F K hk hb hv hB hF hn j s [none] [some i] (by simp) (by simp))
    (by linarith : v i-s-2*q ≤ v i-s+2*q) hs (fun w => w-2*d) (fun w => w+2*d)
    (fun w => by linarith) (D := 4*d) (fun w => by linarith) (fun z hz => by rw [ht z hz,zero_mul])
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hn.ratio_le j) (by positivity)))
  change (jetC * B)^2 * (q⁻¹)^2 * (4*d) * (v i-s+2*q - (v i-s-2*q)) ≤ 16 * (jetC*B)^2 * (d/q)
  exact le_of_eq (by field_simp; ring)

end Var
end Bost.An.Cn
