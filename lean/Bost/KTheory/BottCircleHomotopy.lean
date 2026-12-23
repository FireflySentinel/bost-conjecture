module

public import Bost.BottInst
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section
open scoped unitInterval
open Complex

namespace Bost.KTheory

def bottCircleArg (t : I) : Fin 1 → ℝ := fun _ => 2*(2*(t:ℝ)-1)

def bottArc (t : I) : ℂ :=
  (bottCircleArg t 0 : ℂ) + (Bott.a (bottCircleArg t) : ℂ) * Complex.I

def bottHalfCircle (t : I) : ℂ :=
  Complex.exp (((Real.pi * (1-(t:ℝ)) : ℝ) : ℂ) * Complex.I)

private theorem arc_ne (t : I) : bottArc t ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [bottArc] at hr hi
  have hz : bottCircleArg t = 0 := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact hr
  simp [hz,Bott.a] at hi

private theorem arc_im (t : I) : 0 ≤ (bottArc t).im := by
  simp [bottArc,Bott.a]

private theorem halfCircle_im_pos (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) : 0 < (bottHalfCircle t).im := by
  have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h => h0 (Subtype.ext h.symm))
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => h1 (Subtype.ext h))
  rw [bottHalfCircle,Complex.exp_ofReal_mul_I_im]
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith [Real.pi_pos]

private theorem arc_zero : bottArc 0 = -2 := by
  have h : 1 ≤ ‖bottCircleArg (0:I)‖ := by
    apply le_trans _ (norm_le_pi_norm _ (0 : Fin 1))
    norm_num [bottCircleArg]
  norm_num [bottArc, bottCircleArg,Bott.a,max_eq_left (sub_nonpos.mpr h)]

private theorem arc_one : bottArc 1 = 2 := by
  have h : 1 ≤ ‖bottCircleArg (1:I)‖ := by
    apply le_trans _ (norm_le_pi_norm _ (0 : Fin 1))
    norm_num [bottCircleArg]
  norm_num [bottArc, bottCircleArg,Bott.a,max_eq_left (sub_nonpos.mpr h)]

private theorem halfCircle_zero : bottHalfCircle 0 = -1 := by
  simp [bottHalfCircle,Complex.exp_pi_mul_I]

private theorem halfCircle_one : bottHalfCircle 1 = 1 := by simp [bottHalfCircle]

def bottArcInterp (s t : I) : ℂ := (1-(s:ℝ)) • bottArc t + (s:ℝ) • bottHalfCircle t

theorem bottArcInterp_ne (s t : I) : bottArcInterp s t ≠ 0 := by
  by_cases hs : s=0
  · simpa [bottArcInterp,hs] using arc_ne t
  by_cases ht : t=0
  · intro h
    have he := congrArg Complex.re h
    simp [bottArcInterp,ht,arc_zero,halfCircle_zero] at he
    linarith [s.2.1,s.2.2]
  by_cases ht' : t=1
  · intro h
    have he := congrArg Complex.re h
    simp [bottArcInterp,ht',arc_one,halfCircle_one] at he
    linarith [s.2.1,s.2.2]
  intro h
  have hr : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (fun h => hs (Subtype.ext h.symm))
  have him := congrArg Complex.im h
  simp [bottArcInterp] at him
  have hnon : 0 ≤ (1-(s:ℝ)) * (bottArc t).im := mul_nonneg (sub_nonneg.mpr s.2.2) (arc_im t)
  have hpos : 0 < (s:ℝ) * (bottHalfCircle t).im := mul_pos hr (halfCircle_im_pos _ ht ht')
  linarith

def bottCircleHomotopy (s t : I) : ℂˣ :=
  Units.mk0 (bottArcInterp s t) (bottArcInterp_ne s t) /
    Units.mk0 (star (bottArcInterp s t)) (by rw [ne_eq,star_eq_zero]; exact bottArcInterp_ne s t)

theorem continuous_bottCircleHomotopy : Continuous fun w : I × I => bottCircleHomotopy w.1 w.2 := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun w : I × I => bottArcInterp w.1 w.2 / star (bottArcInterp w.1 w.2)
  have hc : Continuous fun w : I × I => bottArcInterp w.1 w.2 := by
    unfold bottArcInterp bottArc bottHalfCircle bottCircleArg
    fun_prop
  exact hc.div hc.star (fun w => by rw [ne_eq,star_eq_zero]; exact bottArcInterp_ne w.1 w.2)

theorem bottCircleHomotopy_zero (t : I) :
    (bottCircleHomotopy 0 t).val = Bott.circle (bottCircleArg t) := by
  change bottArcInterp 0 t / star (bottArcInterp 0 t) = _
  simp only [bottArcInterp,show ((0:I):ℝ)=0 from rfl,sub_zero,one_smul,zero_smul,add_zero]
  have hd := Bott.den (bottCircleArg t)
  simp only [Bott.b,Fin.sum_univ_one] at hd
  apply Complex.ext
  · rw [show (Bott.circle (bottCircleArg t)).re = Bott.u (bottCircleArg t) by simp [Bott.circle]]
    simp [bottArc, Bott.u, Bott.b, Complex.div_re, Complex.normSq_apply]
    ring
  · rw [show (Bott.circle (bottCircleArg t)).im = Bott.y (bottCircleArg t) 0 by simp [Bott.circle]]
    simp [bottArc, Bott.y,Bott.w,Bott.b, Complex.div_im, Complex.normSq_apply]
    ring

theorem bottCircleHomotopy_one (t : I) :
    (bottCircleHomotopy 1 t).val = Complex.exp ((-2 * Real.pi * (t:ℝ) : ℝ) * Complex.I) := by
  change bottArcInterp 1 t / star (bottArcInterp 1 t) = _
  simp only [bottArcInterp,show ((1:I):ℝ)=1 from rfl,sub_self,zero_smul,one_smul,zero_add]
  unfold bottHalfCircle
  change Complex.exp _ / (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj, ← Complex.exp_sub]
  have he : (((Real.pi * (1-(t:ℝ)) : ℝ) : ℂ) * Complex.I) -
      star ((((Real.pi*(1-(t:ℝ)) : ℝ) : ℂ) * Complex.I)) =
      2 * Real.pi * Complex.I + ((-2 * Real.pi * (t:ℝ) : ℝ) * Complex.I) := by
    push_cast
    simp
    ring
  change Complex.exp ((((Real.pi * (1-(t:ℝ)) : ℝ) : ℂ) * Complex.I) - star ((((Real.pi*(1-(t:ℝ)) : ℝ) : ℂ) * Complex.I))) = _
  rw [he,Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul]

theorem bottCircleHomotopy_left (s : I) : bottCircleHomotopy s 0 = 1 := by
  apply Units.ext
  change bottArcInterp s 0 / star (bottArcInterp s 0)=1
  have h : star (bottArcInterp s 0) = bottArcInterp s 0 := by simp [bottArcInterp,arc_zero,halfCircle_zero]
  rw [h,div_self (bottArcInterp_ne _ _)]

theorem bottCircleHomotopy_right (s : I) : bottCircleHomotopy s 1 = 1 := by
  apply Units.ext
  change bottArcInterp s 1 / star (bottArcInterp s 1)=1
  have h : star (bottArcInterp s 1) = bottArcInterp s 1 := by simp [bottArcInterp,arc_one,halfCircle_one]
  rw [h,div_self (bottArcInterp_ne _ _)]

end Bost.KTheory
