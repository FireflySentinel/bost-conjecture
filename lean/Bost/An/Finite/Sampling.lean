import Bost.An.Finite.Wide

/-! # Sampling a section and interpolating its rows -/
noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

abbrev Mat (A : Type*) := Matrix d.Index d.Index A

def node (hx : x ∈ d.keptCharts) (i : ↥(d.mesh x).nodes) : d.Index := ⟨⟨x,hx⟩,i⟩

def interp (B : d.Mat A) (x : Chart H) (t : Fin x.m → ℝ) : d.Mat A :=
  if hx : x ∈ d.keptCharts then
    ∑ i, (d.mesh x).weight i t • copyRow (d.node hx i) B
  else 0

theorem interp_in (B : d.Mat A) (hx : x ∈ d.keptCharts) (t : Fin x.m → ℝ) :
    d.interp B x t = ∑ i, (d.mesh x).weight i t • copyRow (d.node hx i) B :=
  dite_eq_left hx

theorem interp_out (B : d.Mat A) (hx : x ∉ d.keptCharts) (t : Fin x.m → ℝ) :
    d.interp B x t = 0 := dite_eq_right hx

theorem interp_cont (B : d.Mat A) (x : Chart H) :
    ContinuousOn (d.interp B x) (simplex x.m) := by
  by_cases hx : x ∈ d.keptCharts
  · simp_rw [funext (d.interp_in B hx)]
    exact continuousOn_finsetSum _ fun i _ => ((d.mesh x).cont i).smul continuousOn_const
  · rw [funext (d.interp_out B hx)]
    exact continuousOn_const

theorem interp_norm (B : d.Mat A) (x : Chart H) (t : Fin x.m → ℝ)
    (ht : t ∈ simplex x.m) : ‖d.interp B x t‖ ≤ ‖B‖ := by
  by_cases hx : x ∈ d.keptCharts
  · rw [d.interp_in B hx]
    exact norm_sums_le (fun i => (d.mesh x).nn i t) ((d.mesh x).sum t ht)
      (fun _ _ _ => copyRow_norm _ _)
  · rw [d.interp_out B hx,norm_zero]
    exact norm_nonneg _

def lift (B : d.Mat A) : Sections H (d.Mat A) :=
  sect (d.interp B) (d.interp_cont B) ‖B‖ (d.interp_norm B)

theorem ev_lift (B : d.Mat A) (ht : t ∈ simplex x.m) :
    ev x t (d.lift B) = d.interp B x t :=
  ev_sect _ _ _ _ x ht

theorem lift_norm (B : d.Mat A) : ‖d.lift B‖ ≤ ‖B‖ := by
  apply sect_norm (norm_nonneg _)
  intro x t ht
  rw [d.ev_lift B ht]
  exact d.interp_norm B x t ht

def samp (F : Sections H (d.Mat A)) : d.Mat A :=
  collect d.baseIndex fun i => ev (d.chart i) (d.atNode i).val F

theorem samp_sub (F G : Sections H (d.Mat A)) : d.samp (F-G) = d.samp F - d.samp G := by
  ext i k
  simp only [samp,collect_apply,map_sub,Matrix.sub_apply]

theorem samp_norm (F : Sections H (d.Mat A)) : ‖d.samp F‖ ≤ ‖F‖ :=
  collect_norm _ (norm_nonneg _) fun _ => ev_norm _ _ _

theorem ev_lift_samp (F : Sections H (d.Mat A)) (hx : x ∈ d.keptCharts)
    (ht : t ∈ simplex x.m) : ev x t (d.lift (d.samp F)) =
    ∑ i : ↥(d.mesh x).nodes, (d.mesh x).weight i t • copyRow d.baseIndex (ev x i.val.val F) := by
  rw [d.ev_lift _ ht,d.interp_in _ hx]
  exact Finset.sum_congr rfl fun i _ => rfl

theorem sample_error (F : Sections H (d.Mat A)) (hx : x ∈ d.keptCharts)
    (ht : t ∈ simplex x.m) {c : ℝ}
    (h : ∀ i : ↥(d.mesh x).nodes, (d.mesh x).weight i t ≠ 0 →
      ‖ev x t F - copyRow d.baseIndex (ev x i.val.val F)‖ ≤ c) :
    ‖ev x t (F - d.lift (d.samp F))‖ ≤ c := by
  rw [map_sub,d.ev_lift_samp F hx ht]
  have he := norm_sums_le (f:=fun i : ↥(d.mesh x).nodes =>
      ev x t F - copyRow d.baseIndex (ev x i.val.val F))
    (fun i => (d.mesh x).nn i t) ((d.mesh x).sum t ht) (fun i _ => h i)
  rwa [show (∑ i : ↥(d.mesh x).nodes, (d.mesh x).weight i t •
      (ev x t F - copyRow d.baseIndex (ev x i.val.val F))) =
      ev x t F - ∑ i : ↥(d.mesh x).nodes, (d.mesh x).weight i t •
        copyRow d.baseIndex (ev x i.val.val F) by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_smul,(d.mesh x).sum t ht,one_smul]] at he

end Bost.An.Rows.Scale
