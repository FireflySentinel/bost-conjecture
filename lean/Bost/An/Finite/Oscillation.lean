import Bost.An.Finite.Compression

/-! # Uniform approximation within a time simplex -/
noncomputable section
open MeasureTheory Metric Filter Topology
open scoped unitInterval ENNReal
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {p : H → A} {P : Piece} {x : Chart H} {t s : Fin x.m → ℝ}

def variation (P : Piece) (x : Chart H) (τ : I) (t s : Fin x.m → ℝ) (y : Chart H) :=
  ∫ u in simplex y.m, |d.kernel τ P x t y.g y.J u - d.kernel τ P x s y.g y.J u| *
    (max 1 M)^(y.m+1)

def oscillation (P : Piece) (x : Chart H) (τ : I) (t s : Fin x.m → ℝ) :=
  ∑ y ∈ d.keptCharts, d.variation P x τ t s y

@[simp] theorem osc_self (P : Piece) (x : Chart H) (τ : I) (t : Fin x.m → ℝ) :
    d.oscillation P x τ t t = 0 := by simp [oscillation,variation]

theorem osc_cont (P : Piece) (x : Chart H) (s : Fin x.m → ℝ) :
    Continuous fun z : I × ↥(simplex x.m) => d.oscillation P x z.1 z.2.val s := by
  refine continuous_finsetSum _ fun y _ => ?_
  let f (z : I × ↥(simplex x.m)) (u : Fin y.m → ℝ) :=
    |d.kernel z.1 P x z.2.val y.g y.J u - d.kernel z.1 P x s y.g y.J u| * (max 1 M)^(y.m+1)
  have hc : Continuous (Function.uncurry f) := by
    refine Continuous.mul (Continuous.abs (Continuous.sub ?_ ?_)) continuous_const
    · exact d.kernel_cont P x y.g y.J (by fun_prop) (by fun_prop) (by fun_prop)
    · exact d.kernel_cont P x y.g y.J (by fun_prop) continuous_const (by fun_prop)
  have : CompactSpace ↥(simplex x.m) := isCompact_iff_compactSpace.mp (compact_simplex _)
  exact continuous_parametric_integral_of_continuous (μ:=volume) hc (compact_simplex y.m)

theorem osc_small (P : Piece) (x : Chart H) (s : ↥(simplex x.m)) :
    ∀ᶠ t in 𝓝 s, ∀ τ : I, d.oscillation P x τ t.val s.val ≤ d.tiny := by
  have : CompactSpace ↥(simplex x.m) := isCompact_iff_compactSpace.mp (compact_simplex _)
  have hu := CompactSpace.uniformContinuous_of_continuous (d.osc_cont P x s.val)
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp hu _ d.tpos
  filter_upwards [Metric.ball_mem_nhds s hr] with t ht τ
  have hv := h (a:=(τ,t)) (b:=(τ,s)) (by simpa [Prod.dist_eq] using
    (show dist t s < r from ht))
  simp only [osc_self,Real.dist_eq,sub_zero] at hv
  exact (le_abs_self _).trans hv.le

omit [CompleteSpace A] in
theorem cell_sub (hp : Moment L a M (fun i => ‖p i‖ₑ)) (P : Piece)
    (τ : I) (x : Chart H) (t s : Fin x.m → ℝ) (F : Sections H A) (y : Chart H) :
    ‖d.cell τ p P x t F y - d.cell τ p P x s F y‖ ≤ d.variation P x τ t s y * ‖F‖ := by
  rw [cell,cell,← integral_sub (d.cell_integrable τ p P x t F y)
    (d.cell_integrable τ p P x s F y),variation,← integral_mul_const]
  let c := fun u => |d.kernel τ P x t y.g y.J u - d.kernel τ P x s y.g y.J u| *
    (max 1 M)^(y.m+1) * ‖F‖
  have hc : Continuous c :=
    (((d.kernel_cont P x y.g y.J continuous_const continuous_const continuous_id).sub
      (d.kernel_cont P x y.g y.J continuous_const continuous_const continuous_id)).abs.mul
      continuous_const).mul continuous_const
  refine norm_integral_le_of_norm_le (hc.continuousOn.integrableOn_compact (compact_simplex _))
    (Eventually.of_forall fun u => ?_)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul
    (product_bound hp d.ha _) (ev_norm y u F) (norm_nonneg _) (by positivity))) (abs_nonneg _)

omit [CompleteSpace A] in
theorem partial_sub (hp : Moment L a M (fun i => ‖p i‖ₑ)) (P : Piece)
    (τ : I) (x : Chart H) (t s : Fin x.m → ℝ) (F : Sections H A) :
    ‖d.partialOp τ p P x t F - d.partialOp τ p P x s F‖ ≤
      d.oscillation P x τ t s * ‖F‖ := by
  rw [partialOp,partialOp,← Finset.sum_sub_distrib,oscillation,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => d.cell_sub hp P τ x t s F y)

theorem eval_sub (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long)
    (τ : I) (ht : t ∈ simplex x.m) (hs : s ∈ simplex x.m) (F : Sections H A)
    (h : d.oscillation P x τ t s ≤ d.tiny) :
    ‖ev x t (d.op τ hp hP F) - ev x s (d.op τ hp hP F)‖ ≤ 3*d.tiny*‖F‖ := by
  have a₁ := norm_sub_le_norm_sub_add_norm_sub (ev x t (d.op τ hp hP F))
    (d.partialOp τ p P x t F) (ev x s (d.op τ hp hP F))
  have a₂ := norm_sub_le_norm_sub_add_norm_sub (d.partialOp τ p P x t F)
    (d.partialOp τ p P x s F) (ev x s (d.op τ hp hP F))
  rw [norm_sub_rev (d.partialOp τ p P x s F) (ev x s (d.op τ hp hP F))] at a₂
  have h₃ := (d.partial_sub hp P τ x t s F).trans (mul_le_mul_of_nonneg_right h (norm_nonneg F))
  linarith [d.op_partial hp hP τ ht F,d.op_partial hp hP τ hs F]

end Bost.An.Rows.Scale
