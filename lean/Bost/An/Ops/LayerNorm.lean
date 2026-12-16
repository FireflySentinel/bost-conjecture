import Bost.An.Ops.Layer

/-! # A common integrable majorant for a row and its derivatives -/
noncomputable section
open MeasureTheory Filter Topology
open scoped unitInterval ENNReal ContDiff
namespace Bost.An.Rows.Scale
open Ops Ops.Node Ops.Fiber Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ} {i : ℤ}
  {d : Scale L a M N ε} {τ : I} {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}
  {F : Sections H A} {f : d.Tests τ p}

variable (d p)
def allowance (c : ℝ) (g : Letters H m) (u : Times m) :=
  ∑ _ : ↥(choices m), (d.envelope (fun i => ‖p i‖ₑ) g u * ‖c‖ₑ).toReal
variable {d p} {c : ℝ}

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem envelope_fin (g : Letters H m) (u : Times m) :
    d.envelope (fun i => ‖p i‖ₑ) g u ≠ ⊤ := by
  unfold envelope major charge
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem allowance_int (g : Letters H m) :
    IntegrableOn (d.allowance p c g) (simplex m) := by
  refine ContinuousOn.integrableOn_compact (compact_simplex m) (Continuous.continuousOn ?_)
  have hr := d.hr
  unfold allowance
  simp only [envelope,major,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (zero_le_one.trans (density_one (n:=d.n) hr _))]
  exact continuous_finsetSum _ fun J _ => (continuous_const.mul
    (continuous_const.mul (continuous_density d.n d.ρ m))).mul continuous_const

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem allowance_nn (g : Letters H m) (u : Times m) : 0 ≤ d.allowance p c g u :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem allowance_summable (hp : Moment L a M (fun i => ‖p i‖ₑ)) :
    Summable (fun g : Letters H m => ∫ u in simplex m, d.allowance p c g u) := by
  refine Summable.of_nonneg_of_le (fun g => integral_nonneg (allowance_nn g))
    (fun g => ?_) ((d.costs_summable hp m).mul_right ‖c‖)
  have he := d.costG_ne_top hp g
  rw [← Real.norm_of_nonneg (integral_nonneg (allowance_nn (d:=d) (p:=p) (c:=c) g)
    (μ:=volume.restrict (simplex m))),← toReal_enorm,← toReal_enorm c,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top he enorm_ne_top) ?_
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [costG,Finset.sum_mul,Finset.sum_const,nsmul_eq_mul,cost,← lintegral_mul_const' _ _ enorm_ne_top,← lintegral_const_mul' _ _
    (by finiteness : (↑(Finset.univ : Finset ↥(choices m)).card : ℝ≥0∞) ≠ ⊤)]
  simp only [allowance,Finset.sum_const,nsmul_eq_mul]
  refine lintegral_mono fun u => ?_
  rw [← ofReal_norm,Real.norm_of_nonneg (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_toReal
      (ENNReal.mul_ne_top (envelope_fin _ _) enorm_ne_top)]

omit [CompleteSpace A] in
theorem layer_bound {K : Profile H} {g : Letters H m} {u : Times m}
    (he : ∀ J ∈ choices m, letters (fun i => ‖p i‖ₑ) g *
      ‖rowValue (K (x.path g) (x.clock t u)) (d.conn τ) L d.n d.ρ d.ζ (x.clock t u)
        (x.path g) m x.mark J‖ₑ ≤ d.envelope (fun i => ‖p i‖ₑ) g u) :
    ‖d.layer τ p x t F K g u‖ ≤ d.allowance p (d.scaleMark x t * ‖F‖) g u := by
  rw [layer_eq,Finset.smul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  rw [← toReal_enorm]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (envelope_fin _ _) enorm_ne_top) ?_
  rw [enorm_mul,enorm_norm]
  refine enorm_smul_le.trans ?_
  rw [mul_left_comm (d.envelope _ _ _) ‖d.scaleMark x t‖ₑ]
  refine mul_le_mul' le_rfl ((enorm_smul_prod p g _ _).trans ?_)
  exact mul_le_mul' (he _ J.property) (by
    simp only [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (ev_norm _ _ F))

end Bost.An.Rows.Scale
