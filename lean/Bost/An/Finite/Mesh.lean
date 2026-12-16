import Bost.An.Finite.Oscillation
import Bost.An.Finite.Centres

/-! # A continuous finite interpolation on each closed simplex -/
noncomputable section
open Filter Topology Metric
open scoped unitInterval
namespace Bost.An.Rows

structure Mesh {T : Type} [MetricSpace T] (s : Set T) (R : ↥s → ↥s → Prop) where
  nodes : Finset ↥s
  weight : ↥nodes → T → ℝ
  cont : ∀ i, ContinuousOn (weight i) s
  nn : ∀ i t, 0 ≤ weight i t
  sum : ∀ t ∈ s, ∑ i, weight i t = 1
  near : ∀ i t (ht : t ∈ s), weight i t ≠ 0 → R ⟨t,ht⟩ i.val

theorem mesh_exists {T : Type} [MetricSpace T] {s : Set T} {R : ↥s → ↥s → Prop}
    (hs : IsCompact s) (h : ∀ u, ∀ᶠ t in 𝓝 u, R t u) :
    Nonempty (Mesh s R) := by
  choose r hr hsub using fun u => Metric.mem_nhds_iff.mp (h u)
  have hc : IsCompact (Set.univ : Set ↥s) := isCompact_iff_compactSpace.mp hs |>.isCompact_univ
  obtain ⟨U,hU⟩ := hc.elim_finite_subcover (fun i => Metric.ball i (r i))
    (fun _ => Metric.isOpen_ball)
    (fun u _ => Set.mem_iUnion.mpr ⟨u,Metric.mem_ball_self (hr u)⟩)
  let w (i : ↥U) (t : T) := max 0 (r i.val - dist t i.val.val)
  let b (t : T) := ∑ i, w i t
  have hw (i : ↥U) : Continuous (w i) := by unfold w; fun_prop
  have hb : Continuous b := continuous_finsetSum _ fun i _ => hw i
  have hw₀ (i : ↥U) (t : T) : 0 ≤ w i t := le_max_left _ _
  have hb₀ (t : T) : 0 ≤ b t := Finset.sum_nonneg fun i _ => hw₀ i t
  have hbp (t : T) (ht : t ∈ s) : 0 < b t := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hU (Set.mem_univ (⟨t,ht⟩ : ↥s)))
    obtain ⟨hi',hh⟩ := Set.mem_iUnion.mp hi
    have hp : 0 < w ⟨i,hi'⟩ t :=
      (sub_pos.mpr (show dist t i.val < r i from hh)).trans_le (le_max_right _ _)
    exact hp.trans_le (Finset.single_le_sum (f:=fun j => w j t)
      (fun _ _ => hw₀ _ _) (Finset.mem_univ _))
  refine ⟨⟨U,fun i t => w i t / b t,fun i => (hw i).continuousOn.div hb.continuousOn
    (fun t ht => (hbp t ht).ne'),fun i t => div_nonneg (hw₀ i t) (hb₀ t),?_,?_⟩⟩
  · intro t ht
    rw [← Finset.sum_div]
    exact div_self (hbp t ht).ne'
  · intro i t ht he
    apply hsub i.val
    change dist t i.val.val < r i.val
    by_contra! hh
    exact he (by rw [show w i t = 0 from max_eq_left (sub_nonpos.mpr hh),zero_div])

namespace Scale
variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε)

include d in
theorem epos : 0 < ε := lt_of_lt_of_le (mul_pos (by positivity : 0 < 2 * (N+1:ℝ)) d.hd) d.reach

def Close (x : Chart H) (t s : ↥(simplex x.m)) :=
  (∀ P : Piece, P.Long → ∀ τ : I, d.oscillation P x τ t.val s.val ≤ d.tiny) ∧
  (0.72 < d.q x t.val → dist1 (d.z x t) (d.z x s) ≤ ε)

theorem close_nhd (x : Chart H) (s : ↥(simplex x.m)) :
    ∀ᶠ t in 𝓝 s, d.Close x t s := by
  have hq : Continuous fun t : ↥(simplex x.m) => d.q x t.val :=
    (d.q_cont x).comp continuous_subtype_val
  have h : ∀ᶠ t in 𝓝 s, 0.72 < d.q x t.val → dist1 (d.z x t) (d.z x s) ≤ ε := by
    by_cases hs : 0.70 < d.q x s.val
    · have ht : ∀ᶠ t in 𝓝 s, 0.70 < d.q x t.val :=
        hq.continuousAt.eventually (lt_mem_nhds hs)
      have hl : Tendsto (fun t => dist1 (d.z x t) (d.z x s)) (𝓝 s) (𝓝 0) := by
        refine tendsto_dist1 fun i => ?_
        rw [d.z_eq hs]
        apply ((d.field_cont x i).comp continuous_subtype_val).continuousAt.congr'
        filter_upwards [ht] with t h'
        exact congrFun (d.z_eq h').symm i
      filter_upwards [hl.eventually_le_const d.epos] with t ht _ using ht
    · have ht : ∀ᶠ t in 𝓝 s, d.q x t.val < 0.72 :=
        hq.continuousAt.eventually (gt_mem_nhds (by linarith))
      filter_upwards [ht] with t ht h' using False.elim (not_lt.mpr ht.le h')
  filter_upwards [d.osc_small .r x s,d.osc_small .s x s,h] with t hr hs ht
  refine ⟨?_,ht⟩
  rintro P (rfl|rfl)
  · exact hr
  · exact hs

def mesh (x : Chart H) := (mesh_exists (compact_simplex x.m) (d.close_nhd x)).some

abbrev Index := Σ x : ↥d.keptCharts, ↥(d.mesh x.val).nodes

def chart (j : d.Index) : Chart H := j.1.val
def atNode (j : d.Index) : ↥(simplex (d.chart j).m) := j.2.val
def label (j : d.Index) := d.z (d.chart j) (d.atNode j)
def coeffFun (j : d.Index) := (d.mesh (d.chart j)).weight j.2

theorem coeff_cont (j : d.Index) :
    ContinuousOn (d.coeffFun j) (simplex (d.chart j).m) :=
  (d.mesh (d.chart j)).cont _

theorem coeff_close (j : d.Index) {u : Fin (d.chart j).m → ℝ}
    (hu : u ∈ simplex (d.chart j).m) (h : d.coeffFun j u ≠ 0) :
    d.Close (d.chart j) ⟨u,hu⟩ (d.atNode j) :=
  (d.mesh (d.chart j)).near j.2 u hu h

theorem origin_index : ∃ j : d.Index, d.chart j = Chart.origin H := by
  let x : ↥d.keptCharts := ⟨Chart.origin H,d.kept_origin⟩
  have ht : (0 : Fin x.val.m → ℝ) ∈ simplex x.val.m :=
    ⟨monotone_const,fun i => by simp⟩
  have h := (d.mesh x.val).sum 0 ht
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.symm ▸ one_ne_zero)
  exact ⟨⟨x,j⟩,rfl⟩

def baseIndex : d.Index := d.origin_index.choose
theorem chart_base : d.chart d.baseIndex = Chart.origin H := d.origin_index.choose_spec

end Scale
end Bost.An.Rows
