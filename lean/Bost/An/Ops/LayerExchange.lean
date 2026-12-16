import Bost.An.Ops.LayerTotal
import Bost.An.Ops.LayerDiff

/-! # Differentiation of the full sum on an interior chart -/
noncomputable section
open MeasureTheory Filter Topology
open scoped unitInterval ENNReal ContDiff
namespace Bost.An.Rows.Scale
open Ops Ops.Node Ops.Fiber Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ} {i : ℤ}
  {d : Scale L a M N ε} {τ : I} {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}
  {F : Sections H A} {f : d.Tests τ p}

theorem vary_mark (hi : i ∈ x.mark) (r : ℝ) :
    d.scaleMark (x.omitMark i) (x.vary t i r) = d.scaleMark (x.omitMark i) t := by
  have h : (x.omitMark i).v (x.vary t i r) = Function.update (x.v t) i r := x.v_vary t hi r
  unfold scaleMark
  rw [h,Z_untouched _ _ _ _ _ _ (by rw [Chart.mark_omit]; simp)]
  rfl

theorem exchange_layer (ht : Interior t) (hi : i ∈ x.mark)
    (hp : Moment L a M (fun j => ‖p j‖ₑ)) (F : Sections H A) (m : ℕ) :
    HasDerivAt (fun s => ∑' g, ∫ u in simplex m,
      d.layer τ p (x.omitMark i) (x.vary t i s) F (d.rLayer τ m) g u)
      (∑' g, ∫ u in simplex m,
        d.layer τ p (x.omitMark i) t F (d.pLayer τ m i) g u) (x.v t i) := by
  let y := x.omitMark i
  let z := x.v t i
  let f := fun (g : Letters H m) (s : ℝ) => d.layer τ p y (x.vary t i s) F (d.rLayer τ m) g
  let k := fun (g : Letters H m) (s : ℝ) => d.layer τ p y (x.vary t i s) F (d.pLayer τ m i) g
  let c := d.scaleMark y t * ‖F‖
  obtain ⟨e,he,hv⟩ := Metric.eventually_nhds_iff.mp (x.vary_interior t ht hi)
  let U := Metric.ball z e
  have hz : z ∈ U := Metric.mem_ball_self he
  have hi' (s : ℝ) (hs : s ∈ U) := hv hs
  have hf (g) (s) (hs : s ∈ U) : IntegrableOn (f g s) (simplex m) :=
    (total_piece (d:=d) (τ:=τ) (x:=y) (.inl rfl) (hi' s hs) hp F m).int g
  have hk (g) (s) (hs : s ∈ U) : IntegrableOn (k g s) (simplex m) :=
    (total_part (d:=d) (τ:=τ) (x:=y) (x.old i hi) (hi' s hs) hp F m).int g
  have hb (g) (u) (hu : u ∈ simplex m) (s) (hs : s ∈ U) : ‖k g s u‖ ≤ d.allowance p c g u := by
    unfold c
    rw [← vary_mark (d:=d) (t:=t) hi s]
    exact pBound (x.old i hi) (x:=y) (hi' s hs) g u hu
  have hx : HasDerivAt (fun s => ∑' g, ∫ u in simplex m, f g s u)
      (∑' g, ∫ u in simplex m, k g z u) z := by
    refine hasDerivAt_tsum_of_isPreconnected (g:=fun g s => ∫ u in simplex m, f g s u)
      (g':=fun g s => ∫ u in simplex m, k g s u)
      (allowance_summable (d:=d) (c:=c) hp) Metric.isOpen_ball
      (convex_ball z e).isPreconnected ?_ ?_ hz
      (total_piece (d:=d) (τ:=τ) (x:=y) (.inl rfl) (hi' z hz) hp F m).sum.summable hz
    · intro g s hs
      have hu := Metric.isOpen_ball.mem_nhds hs
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f g) (F':=k g)
        (bound:=d.allowance p c g) hu ?_ (hf g s hs) (hk g s hs).aestronglyMeasurable
        ?_ (allowance_int g) ?_).2
      · filter_upwards [hu] with r hr using (hf g r hr).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurable_simplex m)] with u hu using hb g u hu
      exact Eventually.of_forall fun u r _ => layer_deriv (t:=t) hi g u r
    intro g s hs
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hk g s hs).norm
      (allowance_int g) ?_)
    filter_upwards [ae_restrict_mem (measurable_simplex m)] with u hu using hb g u hu s hs
  simpa only [f,k,z,y,x.vary_self t i (x.old i hi)] using hx

end Bost.An.Rows.Scale
