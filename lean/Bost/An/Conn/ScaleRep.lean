import Bost.An.Conn.Representation

/-! # A common direct sum for the smooth part of the curvature -/
open MeasureTheory Set
noncomputable section
namespace Bost.An.Cn.Par
open Fisher
variable {H : Type} [Group H] {L : WordLen H} {f : Fix} {p : Par L f}
  {b : ℤ → H} {v : ℤ → ℝ} {n : ℕ}

def lagEnergy (p : Par L f) (n : ℕ) (b : ℤ → H) (j : ℕ) (i : ℤ) : ℝ :=
  4 * (Cmu 1)^2 * (n:ℝ)^(3/2:ℝ) * (ell L b i)^2 * f.colC *
    (p.R:ℝ)^(-(1/8):ℝ) * decay j

def lagHS (j : ℕ) : ℝ := 4 / (1+j:ℝ)^2

def lagMat (p : Par L f) (n : ℕ) (b : ℤ → H) (v : ℤ → ℝ) (j : ℕ) (s : ℝ) (i k : ℤ) :=
  (n:ℝ) * layM (p.chan j).toSmoothField (p.chan j).K (p.E n j) (p.dl n (j+1)) v b s i k

theorem Adm.lagEnergy_le (hn : p.Adm n) (j : ℕ) (b : ℤ → H) (i : ℤ) :
    4 * (Cmu 1)^2 * ((n:ℝ) * ((1+j:ℝ) * √(p.dl n (j+1)))) *
      (f.ach p.R j * ell L b i)^2 / p.dl n j ≤ p.lagEnergy n b j i := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn.pos
  have he : (n:ℝ)^(3/2:ℝ) = (n:ℝ) * √(n:ℝ) := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add h,Real.rpow_one,Real.sqrt_eq_rpow]
  have hb : 0 < bs p.R f.J j := by linarith [(p.bs_step j).1]
  have hc : 0 < bs p.R f.J (j+1) := by linarith [(p.bs_step (j+1)).1]
  unfold lagEnergy
  rw [mul_assoc _ _ (decay j),mul_assoc _ f.colC,← mul_assoc f.colC]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (p.fisher_decay j) (by positivity))
  rw [he,dl,dl,Real.sqrt_div hc.le]
  have hh := Real.sq_sqrt h.le
  field_simp
  rw [hh]

theorem Adm.lagRep (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) {j : ℕ} (hj : j < p.lev n)
    (W : Set ℝ) : Nonempty (Rep W (p.lagEnergy n b j) (lagHS j) (p.lagMat n b v j)) := by
  let A := p.chan j
  let : MeasurableSpace A.Lab := ⊤
  let : MeasurableSingletonClass A.Lab := ⟨fun _ => trivial⟩
  obtain ⟨T,hT⟩ := Y_labels A.toSmoothField hb
  have ht (o : A.Lab) (ho : o ∉ T) (u : ℝ) : A.Y (avg (p.E n j) v b u) o = 0 :=
    (hT o ho _ _ u 0).1
  have hp := avg_prob hb (hn.E_dist hj.le) hv
  let d := p.dl n (j+1)
  let m := (1+j:ℝ) * √d
  let c := √((n:ℝ)*m)
  let w := 1/(2*m)
  have hd : 0 < d := hn.dl_pos _
  have hm : 0 < m := by unfold m; positivity
  have hc : c^2 = (n:ℝ)*m := Real.sq_sqrt (by positivity)
  have hX := col_norm A T hn hj.le hb hv ht c
  have hK := ker_norm A T hd hb (hn.E_smooth j) hp ht w
  refine ⟨⟨T × ℝ,Sheet.vol T,col A T (p.E n j) b v c,ker A T (p.E n j) b v d w,?_,?_,?_⟩⟩
  · intro i
    refine ⟨(hX i).1,(hX i).2.trans ?_⟩
    rw [hc]
    exact hn.lagEnergy_le j b i
  · intro s _
    refine ⟨(hK s).1,(hK s).2.trans (le_of_eq ?_)⟩
    unfold w m lagHS
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hd.le]
    field_simp
    ring
  · intro s _ i k
    have hh := Fisher.pairing A T hp (fun o ho i u => (hT o ho _ _ u i).2.2.1) c w s
      (fun i => (hX i).1) (hK s).1
    rw [hh,hh,hc,layM_skew A.toSmoothField A.K hb A.K_symm _ _ _ _ i k]
    change (n:ℝ) * layM A.toSmoothField A.K (p.E n j) d v b s i k = _
    unfold w
    field_simp
    ring

end Bost.An.Cn.Par
