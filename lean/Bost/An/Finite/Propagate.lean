import Bost.An.Finite.Mask
import Bost.An.Finite.Realize

/-! # Norm of the entries beyond the propagation radius -/
noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

variable [CompleteSpace A] {q : H → d.Mat A} {p : Ell1 H A}

omit [CompleteSpace A] in
theorem cell_mask (hq : Moment L a M (fun i => ‖q i‖ₑ)) (hP : P.Long)
    (h1 : ‖(1:A)‖ ≤ 1) (i : d.Index) (y : Chart H) :
    ‖d.cell 1 q P (d.chart i) (d.atNode i).val (d.lift (d.mask A i)) y‖ ≤
      d.fee (fun i => ‖q i‖ₑ) y * d.tiny := by
  refine d.cost_est (y:=y) hq d.tpos.le fun u hu => ?_
  by_cases hz : ev y u (d.lift (d.mask A i)) = 0
  · rw [hz,mul_zero,smul_zero,← ofReal_norm,norm_zero,ENNReal.ofReal_zero]; exact zero_le
  have hf := d.kernel_far hP (d.atNode i).property y.sub hu (fun i => ‖q i‖ₑ) y.g
    (fun hk hn => hz (d.mask_zero A i hu (d.time_lower (y:=y) hP (d.atNode i).property hu hk) hn))
  have hb : ‖ev y u (d.lift (d.mask A i))‖ₑ ≤ 1 := by
    rw [← ofReal_norm,ENNReal.ofReal_le_one]
    exact (ev_norm _ _ _).trans ((d.lift_norm _).trans (d.mask_norm h1 i))
  refine (enorm_smul_prod q y.g _ _).trans ?_
  rw [mul_comm (d.envelope _ _ _)]
  exact (mul_le_of_le_one_right zero_le hb).trans hf

theorem eval_mask (hq : Moment L a M (fun i => ‖q i‖ₑ)) (hP : P.Long)
    (h1 : ‖(1:A)‖ ≤ 1) (i : d.Index) :
    ‖ev (d.chart i) (d.atNode i).val (d.op 1 hq hP (d.lift (d.mask A i)))‖ ≤ d.X * d.tiny := by
  rw [d.op_eq hq hP 1 (d.atNode i).property]
  have hs := d.cell_summable hq hP 1 (d.atNode i).property (d.lift (d.mask A i))
  have hb := d.fees hq
  refine (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (d.cell_mask hq hP h1 i) (hb.1.mul_right d.tiny)).trans ?_)
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hb.2 d.tpos.le

theorem discarded (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long)
    (h1 : ‖(1:A)‖ ≤ 1) :
    ‖d.mat p P 1 - (d.cutKer P).eval p‖ ≤ d.X * d.tiny := by
  refine Ell1.matrix_norm_le (mul_nonneg d.xpos.le d.tpos.le) fun i => ?_
  simp_rw [d.mask_mul p P i, d.mat_mul hp hP, samp, collect_apply]
  exact (Ell1.matrix_row_sum_le _ d.baseIndex).trans
    (d.eval_mask (q:=wide d.baseIndex p) (wide_moment d.baseIndex hp) hP (ell_norm_one H h1) i)

end Bost.An.Rows.Scale
