import Bost.An.Finite.Corner

/-! # At the initial point the compressed row splits the input idempotent -/
noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

variable [CompleteSpace A] {p : Ell1 H A}

theorem partial_embed (q : H → d.Mat A) (x : Chart H) (t : Fin x.m → ℝ) :
    d.partialOp 0 q .r x t (d.lift (d.embed A)) =
      d.partialOp 0 q .r x t (scalarInput (spread d.baseIndex 1)) := by
  refine Finset.sum_congr rfl fun y hy => ?_
  exact setIntegral_congr_fun (measurable_simplex y.m) fun u hu => by
    rw [d.lift_embed A hy hu]

theorem embed_estimate {q : H → d.Mat A} (hq : Moment L a M (fun i => ‖q i‖ₑ))
    (hs : Summable fun i => ‖q i‖) (h1 : ‖(1:A)‖ ≤ 1)
    (hx : x.J = ∅) (ht : t ∈ simplex x.m) :
    ‖ev x t (d.op 0 hq long_r (d.lift (d.embed A))) -
      (∑' i, q i)*(∑' i, q i) * spread d.baseIndex 1‖ ≤ d.tiny := by
  rw [d.op_exact hq long_r 0 ht _ (fun y hy u hu =>
    (d.ev_lift _ hu).trans (d.interp_out _ hy u)),d.partial_embed]
  erw [← d.scalar_row (q:=q) hq hs (spread d.baseIndex (1:A)) hx ht,norm_sub_rev]
  exact (d.op_partial hq long_r 0 ht _).trans (mul_le_of_le_one_right d.tpos.le
    ((scalarInput_norm _).trans ((norm_spread _ _).le.trans h1)))

theorem initial_row (hp : Moment L a M (fun i => ‖p i‖ₑ)) (h1 : ‖(1:A)‖ ≤ 1)
    (he : p*p=p) (hx : x.J = ∅) (ht : t ∈ simplex x.m) :
    ‖ev x t (d.wideOp hp 0 long_r (d.lift (d.embed (Ell1 H A)))) - spread d.baseIndex p‖ ≤
      d.tiny := by
  have hs : Summable fun i => ‖wide d.baseIndex p i‖ := by
    simpa only [wide_norm] using! p.summable_norm
  have hh := d.embed_estimate (q:=wide d.baseIndex p) (wide_moment d.baseIndex hp) hs
    (ell_norm_one H h1) hx ht
  rwa [(wide_hasSum _ _).tsum_eq,spread_mul,he,spread_mul,mul_one] at hh

theorem initial (hp : Moment L a M (fun i => ‖p i‖ₑ)) (h1 : ‖(1:A)‖ ≤ 1)
    (he : p*p=p) :
    d.scale.Err 0 (d.mat p .r 0 * d.embed (Ell1 H A)) (d.embed (Ell1 H A) * d.corner p) := by
  apply Proj.Scale.Err.tiny
  rw [d.embed_corner]
  refine Ell1.matrix_norm_le d.tpos.le fun i => ?_
  by_cases h : d.blank i
  · rw [d.mat_mul hp long_r]
    have hh := d.initial_row hp h1 he (x:=d.chart i) h (d.atNode i).property
    refine le_trans ?_ ((Ell1.matrix_row_sum_le _ d.baseIndex).trans hh)
    exact Finset.sum_le_sum fun j _ => le_of_eq (by
      rw [Matrix.sub_apply,col_apply,ite_eq_left h,samp,collect_apply,Matrix.sub_apply,spread_apply]
      rfl)
  · rw [show (∑ j, ‖(d.mat p .r 0 * d.embed (Ell1 H A) - col d.baseIndex d.blank p) i j‖) = 0 from
      Finset.sum_eq_zero fun j _ => by
        rw [Matrix.sub_apply,Matrix.mul_apply,col_apply,ite_eq_right h,sub_zero]
        simp only [d.mat_r p i,ite_eq_right h,zero_mul,Finset.sum_const_zero,norm_zero]]
    exact d.tpos.le

end Bost.An.Rows.Scale
