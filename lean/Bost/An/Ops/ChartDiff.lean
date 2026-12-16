import Bost.An.Ops.LayerExchange

/-! # Tangential derivatives of the R operator -/
noncomputable section
open MeasureTheory Filter Topology
open scoped unitInterval ENNReal ContDiff
namespace Bost.An.Rows.Scale
open Ops Ops.Node Ops.Fiber Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ} {i : ℤ}
  {d : Scale L a M N ε} {τ : I} {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}
  {F : Sections H A} {f : d.Tests τ p}

theorem total_R (ht : Interior t) (hp : Moment L a M (fun i => ‖p i‖ₑ))
    (hf : (d.data τ p).Matches F f) (m : ℕ) :
    Total (m:=m) (d.layer τ p x t F (d.rLayer τ m))
      ((x.node t ht).center ((space.ops (d.conn τ) p).r m f) x.mark) := by
  have h := total_piece (d:=d) (τ:=τ) (.inl rfl) ht hp F m
  rw [action_apply (.inl rfl) x t ht hf,action_R ht f (flat_absolute (.inl rfl) ht hf hp m),
    value_eq _ ht,space.weightedRow] at h
  rw [Chart.node_value]
  rwa [show Row.weight L d.n d.ρ d.ζ (x.toRow t ht) = d.scaleMark x t from rfl,
    smul_inv_smul₀ (scale_pos (d:=d) (x:=x) (t:=t)).ne'] at h

theorem read_zero {C : Conn H} (ht : Interior t) (f : space.relative C p)
    (J : Finset ℤ) (hJ : ∀ j ∈ J, j ≤ 0) :
    (x.node t ht).read f.val J = (x.node t ht).center f J := by
  rw [read_center (x.node t ht) f J hJ,show (x.node t ht).v (x.node t ht).l = 0 by simp [Chart.node],
    cut_one (by norm_num : (0:ℝ) ≤ 2),one_smul]

theorem omit_field {C : Conn H} (ht : Interior t) (hi : i ∈ x.mark)
    (r : ℝ) (hr : Interior (x.vary t i r)) (f : space.relative C p) :
    (x.node t ht).field f.val (Function.update (x.node t ht).v i r) (x.mark.erase i) =
      ((x.omitMark i).node (x.vary t i r) hr).center f (x.omitMark i).mark := by
  let y := x.omitMark i
  have hv : Function.update (x.node t ht).v i r = (y.node (x.vary t i r) hr).v := by
    funext j
    have hn := x.old i hi
    have he : y.v (x.vary t i r) = Function.update (x.v t) i r := x.v_vary t hi r
    by_cases hj : j = i
    · subst j; simp [Chart.node,hn.le,he]
    simp [Chart.node,he,hj]
  rw [hv,← read_zero (x:=y) hr f y.mark (fun j hj => (y.old j hj).le),
    show y.mark = x.mark.erase i from x.mark_omit _]
  rfl

theorem total_pd (ht : Interior t) (hi : i ∈ x.mark) (hp : Moment L a M (fun i => ‖p i‖ₑ))
    (hf : (d.data τ p).Matches F f) (m : ℕ) :
    Total (m:=m) (d.layer τ p (x.omitMark i) t F (d.pLayer τ m i))
      (pd i (fun v => (x.node t ht).field ((space.ops (d.conn τ) p).r m f).val v (x.mark.erase i))
        (x.node t ht).v) := by
  let y := x.omitMark i
  let u := (space.ops (d.conn τ) p).r m f
  have he := exchange_layer (d:=d) (τ:=τ) ht hi hp F m
  have hu : HasDerivAt (fun s => (x.node t ht).field u.val
      (Function.update (x.node t ht).v i s) (x.mark.erase i))
      (∑' g, ∫ v in simplex m, d.layer τ p y t F (d.pLayer τ m i) g v)
      (x.v t i) := by
    apply he.congr_of_eventuallyEq
    filter_upwards [x.vary_interior t ht hi] with r hr
    rw [omit_field ht hi r hr u]
    exact (total_R (x:=y) hr hp hf m).value.symm
  unfold pd
  rw [show (x.node t ht).v i = x.v t i from ite_eq_left (x.old i hi).le,hu.deriv]
  exact total_part (x.old i hi) (x:=y) ht hp F m

def drift (d : Scale L a M N ε) (τ : I) (p : H → A) (x : Chart H) (t : Fin x.m → ℝ)
    (ht : Interior t) (F : Sections H A) (g : Letters H m) (u : Times m) :=
  ∑ i ∈ x.mark, (-1:ℝ)^(x.mark.filter (· < i)).card •
    (d.layer τ p (x.omitMark i) t F (d.pLayer τ m i) g u +
      (d.conn τ).endpoint x.b (x.node t ht).v 0 i •
        d.layer τ p (x.omitMark i) t F (d.rLayer τ m) g u)

theorem total_drift (ht : Interior t) (hp : Moment L a M (fun i => ‖p i‖ₑ))
    (hf : (d.data τ p).Matches F f) (m : ℕ) :
    let c := space.ops (d.conn τ) p
    Total (m:=m) (d.drift τ p x t ht F)
      ((x.node t ht).center ((c.D * c.r m) f) x.mark) := by
  let c := space.ops (d.conn τ) p
  let y := x.node t ht
  have hi : ∀ i ∈ x.mark, i ≤ y.l := fun i h => (x.old i h).le
  have hz : y.l ∉ x.mark := fun h => lt_irrefl _ (x.old _ h)
  change Total _ (y.center (c.D (c.r m f)) x.mark)
  rw [← read_zero ht _ _ hi,← D_old (x.node_tail t ht) (c.r m f) _ hi hz,
    diff (x.node_tail t ht) _ _ hi,cov,Gr.add_apply,Gr.d_apply,Conn.liftForm,Conn.form,
    mapHom_oneForm,oneForm_mul_apply,← Finset.sum_add_distrib]
  unfold drift
  refine Total.finite _ fun i h => ?_
  have hr := total_R (x:=x.omitMark i) ht hp hf m
  have hu : ((x.omitMark i).node t ht).center (c.r m f) (x.omitMark i).mark =
      y.field (c.r m f).val y.v (x.mark.erase i) := by
    rw [← read_zero (x:=x.omitMark i) ht _ _ (fun j hj => ((x.omitMark i).old j hj).le),
      Chart.mark_omit]
    rfl
  rw [hu] at hr
  rw [← smul_add,← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one,
    ← Algebra.smul_def]
  exact ((total_pd ht h hp hf m).add (hr.smul _)).smul _

end Bost.An.Rows.Scale
