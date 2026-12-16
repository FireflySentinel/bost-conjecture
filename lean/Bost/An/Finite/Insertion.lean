import Bost.An.Finite.Sampling

/-! # Error of inserting interpolation between two operators -/
noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

variable [CompleteSpace A] {q : H → d.Mat A}
  (hq : Moment L a M (fun i => ‖q i‖ₑ))
  (hfix : ∀ i, spread d.baseIndex 1 * q i = q i)

theorem op_apply_bound {V : Type*} [NormedRing V] [NormedAlgebra ℝ V] [CompleteSpace V]
    {u : H → V} (hu : Moment L a M (fun i => ‖u i‖ₑ))
    (hP : P.Long) (τ : I) (F : Sections H V) :
    ‖d.op τ hu hP F‖ ≤ d.X * ‖F‖ :=
  ((d.op τ hu hP).le_opNorm F).trans
    (mul_le_mul_of_nonneg_right (d.op_norm τ hu hP) (norm_nonneg _))

omit [CompleteSpace A] in
theorem global_error (F : Sections H (d.Mat A)) :
    ‖F - d.lift (d.samp F)‖ ≤ 2 * ‖F‖ := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((d.lift_norm _).trans (d.samp_norm F)))

include hfix in
theorem local_error (hP : P.Long) (τ : I) (F : Sections H (d.Mat A))
    (hx : x ∈ d.keptCharts) (ht : t ∈ simplex x.m) :
    ‖ev x t (d.op τ hq hP F - d.lift (d.samp (d.op τ hq hP F)))‖ ≤ 3 * d.tiny * ‖F‖ := by
  apply d.sample_error _ hx ht
  intro i hi
  rw [copyRow_spread,d.op_left (q:=q) hq hP hfix τ i.val.property F]
  exact d.eval_sub hq hP τ ht i.val.property F (((d.mesh x).near i t ht hi).1 P hP τ)

include hfix in
theorem insertion (hP : P.Long) (hQ : Q.Long) (τ : I) (F : Sections H (d.Mat A)) :
    ‖d.op τ hq hP (d.op τ hq hQ F - d.lift (d.samp (d.op τ hq hQ F)))‖ ≤
      5 * d.X * d.tiny * ‖F‖ := by
  have h := d.op_restrict hq hP τ _
    (mul_nonneg (mul_nonneg (by norm_num) d.tpos.le) (norm_nonneg F))
    (fun x hx _ ht => d.local_error hq hfix hQ τ F hx ht)
  have h' := (d.global_error (d.op τ hq hQ F)).trans
    (mul_le_mul_of_nonneg_left (d.op_apply_bound hq hQ τ F) (by norm_num))
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left h' d.tpos.le) le_rfl).trans_eq
    (by ring))

end Bost.An.Rows.Scale
