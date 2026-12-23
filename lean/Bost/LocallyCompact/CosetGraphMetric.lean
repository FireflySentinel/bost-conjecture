module

public import Bost.Analytic.CosetGraphGrowth
public import Bost.LocallyCompact.CosetCentre
public import Bost.KDefs

@[expose] public section

noncomputable section
open Set Topology
open scoped ContDiff

namespace Bost.Analytic.CosetGraph

variable {Q : Type*} [TopologicalSpace Q] [Group Q] [IsTopologicalGroup Q]
  (U : OpenSubgroup Q) (C : Set Q) (hgen : Subgroup.closure C = ⊤)

@[instance_reducible] def graphMetric : MetricSpace (Vertex U) := by
  refine MetricSpace.ofDistTopology (fun x y => ((graph U C).dist x y : ℝ))
    (fun x => by simp) (fun x y => by rw [SimpleGraph.dist_comm])
    (fun x y z => by exact_mod_cast (connected U C hgen).dist_triangle (u := x) (v := y) (w := z))
    ?_ (fun x y h => (connected U C hgen).dist_eq_zero_iff.mp (by exact_mod_cast h))
  intro s
  constructor
  · intro _ x hx
    refine ⟨1, zero_lt_one, fun y hy => ?_⟩
    have hl : (graph U C).dist x y < 1 := by exact_mod_cast hy
    have he : x = y := (connected U C hgen).dist_eq_zero_iff.mp (by omega)
    exact he ▸ hx
  · intro _
    exact isOpen_discrete s

theorem graphMetric_isometricSMul :
    letI := graphMetric U C hgen
    IsIsometricSMul Q (Vertex U) := by
  let := graphMetric U C hgen
  exact ⟨fun g => Isometry.of_dist_eq (fun x y => by
    change ((graph U C).dist (g • x) (g • y) : ℝ) = ((graph U C).dist x y : ℝ)
    rw [dist_smul U C hgen g x y])⟩

theorem finite_metricBall (hU : IsCompact (U : Set Q)) (hC : IsCompact C) :
    letI := graphMetric U C hgen
    ∃ d : ℕ, 1 ≤ d ∧ ∀ (r : ℝ) (x : Vertex U),
      (Metric.ball x r).Finite ∧ (Metric.ball x r).ncard ≤ d^⌈r⌉₊ := by
  let := graphMetric U C hgen
  obtain ⟨d,hd,h⟩ := finite_closedBall_and_ncard_le U C hgen hU hC
  refine ⟨d,hd,fun r x => ?_⟩
  obtain ⟨hfinite,hcount⟩ := h ⌈r⌉₊ x
  have hle : Metric.ball x r ⊆ {y | (graph U C).dist x y ≤ ⌈r⌉₊} := by
    intro y hy
    have hh := (Metric.mem_ball.mp hy).le.trans (Nat.le_ceil r)
    change ((graph U C).dist y x : ℝ) ≤ (⌈r⌉₊ : ℝ) at hh
    rw [SimpleGraph.dist_comm] at hh
    exact_mod_cast hh
  exact ⟨hfinite.subset hle, (Set.ncard_le_ncard hle hfinite).trans hcount⟩

def terminalCentre (r : ℝ) (P : Vertex U →₀ ℝ) (y : Vertex U) : ℝ :=
  letI := graphMetric U C hgen
  LocallyCompact.centreSelect r P y

theorem terminalCentre_equivariance (r : ℝ) (g : Q) (P : Vertex U →₀ ℝ) (y : Vertex U) :
    terminalCentre U C hgen r (P.mapDomain (g • ·)) (g • y) = terminalCentre U C hgen r P y := by
  let := graphMetric U C hgen
  let := graphMetric_isometricSMul U C hgen
  exact LocallyCompact.centreSelect_smul r g P y

theorem terminalCentre_probability {r : ℝ} (hr : 0 < r) (P : Vertex U →₀ ℝ)
    (hU : IsCompact (U : Set Q)) (hC : IsCompact C) {y : Vertex U}
    (hy : letI := graphMetric U C hgen; 0.69 ≤ LocallyCompact.centreScore r P y) :
    ∑ᶠ z, terminalCentre U C hgen r P z = 1 := by
  let := graphMetric U C hgen
  obtain ⟨d,hd,hfin⟩ := finite_metricBall U C hgen hU hC
  exact LocallyCompact.centreSelect_sum_eq_one hr P (fun x => (hfin (2*r) x).1) hy

theorem terminalCentre_smooth {r : ℝ} (hr : 0 < r) (S : Finset (Vertex U)) (y : Vertex U)
    (hU : IsCompact (U : Set Q)) (hC : IsCompact C) :
    ContDiff ℝ ∞ fun u : S → ℝ => terminalCentre U C hgen r (∑ i : S, Finsupp.single i.val (u i)) y := by
  let := graphMetric U C hgen
  obtain ⟨d,hd,hfin⟩ := finite_metricBall U C hgen hU hC
  unfold terminalCentre
  exact LocallyCompact.centreSelect_smooth hr S y (fun x => (hfin (2*r) x).1)

theorem terminalCentre_uniform_support {r : ℝ} (hr : 0 < r)
    (hU : IsCompact (U : Set Q)) (hC : IsCompact C) :
    ∃ M : ℕ, ∀ (P : Vertex U →₀ ℝ), (∀ x, 0 ≤ P x) → P.sum (fun _ p => p) = 1 →
      (∃ y, letI := graphMetric U C hgen; 0.69 ≤ LocallyCompact.centreScore r P y) →
      (Function.support (terminalCentre U C hgen r P)).Finite ∧
        (Function.support (terminalCentre U C hgen r P)).ncard ≤ M := by
  let := graphMetric U C hgen
  obtain ⟨d,hd,hfin⟩ := finite_metricBall U C hgen hU hC
  refine ⟨d^⌈4*r⌉₊, fun P hn hP ⟨y,hy⟩ => ?_⟩
  have hle : Function.support (terminalCentre U C hgen r P) ⊆ Metric.ball y (4*r) :=
    LocallyCompact.centreSelect_support_in_ball hr P hn hP (by linarith)
  obtain ⟨hF,hcard⟩ := hfin (4*r) y
  exact ⟨hF.subset hle, (Set.ncard_le_ncard hle hF).trans hcard⟩

def terminalPosition {r : ℝ} (hr : 0 < r) (P : Vertex U →₀ ℝ)
    (hn : ∀ x, 0 ≤ P x) (hP : P.sum (fun _ p => p) = 1)
    (hU : IsCompact (U : Set Q)) (hC : IsCompact C)
    (hy : ∃ y, letI := graphMetric U C hgen; 0.69 ≤ LocallyCompact.centreScore r P y) :
    EFin (Vertex U) := by
  letI := graphMetric U C hgen
  refine ⟨terminalCentre U C hgen r P, LocallyCompact.centreSelect_nonneg r P, ?_, ?_⟩
  · obtain ⟨M,hM⟩ := terminalCentre_uniform_support U C hgen hr hU hC
    exact (hM P hn hP hy).1
  · exact terminalCentre_probability U C hgen hr P hU hC hy.choose_spec

end Bost.Analytic.CosetGraph
