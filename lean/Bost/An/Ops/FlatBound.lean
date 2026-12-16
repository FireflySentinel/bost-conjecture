import Bost.An.Ops.ChartIntegral
import Bost.An.Rows.Term

/-! # Absolute convergence of the sum over complete paths -/
noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal
namespace Bost.An.Rows.Scale
open Ops Ops.Node Ops.Fiber Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ}
  {d : Scale L a M N ε} {τ : I} {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}
  {ht : Interior t} {u : Times m} {w : Fin m → H} {y : Node H}
  {F : Sections H A} {f : d.Tests τ p}

theorem flat_ae (hP : P.Long) (ht : Interior t) (hf : (d.data τ p).Matches F f)
    (g : Letters H m) :
    (d.flat τ p P x t f g) =ᵐ[volume] (simplex m).indicator (fun u =>
      ∑ J : ↥(choices m), d.kernel τ P x t g J.val u • (product p g * ev (target g J) u F)) := by
  have he := ae_interior m
  rw [ae_restrict_iff' (measurable_simplex m)] at he
  filter_upwards [he] with u hu
  by_cases h : u ∈ simplex m
  swap
  · rw [flat,Set.indicator_of_notMem h,Set.indicator_of_notMem
      (show u ∉ {u | Interior u} from fun e => h e.1)]
  rw [flat,Set.indicator_of_mem h,Set.indicator_of_mem (show u ∈ {u | Interior u} from hu h),
    ← term_eq hP ht (hu h)]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hh : Interior (m := (target g J).m) u := hu h
  rw [value_eq f hh]
  rw [show ev (target g J) u F =
    space.weightedRow L d.n d.ρ d.ζ f ((target g J).toRow u hh) from hf ⟨_,_,hh⟩]

theorem flat_absolute (hP : P.Long) (ht : Interior t) (hf : (d.data τ p).Matches F f)
    (hp : Moment L a M (fun i => ‖p i‖ₑ)) (m : ℕ) :
    Absolute (m:=m) (d.flat τ p P x t f) := by
  classical
  let B (g : Letters H m) (J : ↥(choices m)) (u : Times m) :=
    d.kernel τ P x t g J.val u • (product p g * ev (target g J) u F)
  have hi (g : Letters H m) (J : ↥(choices m)) : IntegrableOn (B g J) (simplex m) :=
    d.term_integrable τ p P x t F g J
  have hs (g : Letters H m) : IntegrableOn (fun u => ∑ J, B g J u) (simplex m) :=
    integrable_finsetSum _ (fun J _ => hi g J)
  refine ⟨fun g => ((hs g).integrable_indicator (measurable_simplex m)).congr
    (flat_ae hP ht hf g).symm,?_⟩
  refine Summable.of_nonneg_of_le (fun g => integral_nonneg fun u => norm_nonneg _)
    (fun g => ?_) ((d.costs_summable hp m).mul_right ‖F‖)
  have he : (∫ u, ‖d.flat τ p P x t f g u‖) =
      ∫ u in simplex m, ‖∑ J, B g J u‖ := by
    rw [← integral_indicator (measurable_simplex m)]
    apply integral_congr_ae
    filter_upwards [flat_ae hP ht hf g] with u hu
    rw [hu,Set.indicator_apply,Set.indicator_apply]
    split <;> simp [B]
  rw [he]
  have hj (J : ↥(choices m)) (_ : J ∈ Finset.univ) := (hi g J).norm
  apply le_trans (integral_mono (hs g).norm (integrable_finsetSum _ hj)
    (fun u => norm_sum_le _ _))
  rw [integral_finsetSum _ hj]
  have hn := d.costG_ne_top hp g
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs,← toReal_enorm,← toReal_enorm F,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hn enorm_ne_top) ?_
  refine d.cost_bound enorm_ne_top ?_
  intro J u hu
  rw [enorm_norm]
  refine (enorm_smul_prod p g _ _).trans (mul_le_mul' (d.kernel_le hP ht.1 J.property hu _ τ g) ?_)
  simp only [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (ev_norm _ _ F)

end Bost.An.Rows.Scale
