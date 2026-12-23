module

public import Bost.Graph.Truncation.Length
public import Bost.Analytic.CosetGraphGrowth
public import Bost.Connection.Score
public import Bost.Bounds.Matrix
public import Bost.Index.Cuts
public import Bost.Index.FlatImage
public import Bost.Index.RowContinuity

@[expose] public section

noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure Topology WithLp
open scoped Matrix.Norms.Operator

namespace Bost.Index

open Bost.LocallyCompact Bost.Bounds

section Graph

variable {G X : Type*} [Group G] [MulAction G X]
  [MulAction.IsPretransitive G X] (Γ : SimpleGraph X) (hΓ : Γ.Connected)

@[instance_reducible]
def transferGraphMetric : MetricSpace X := by
  letI : TopologicalSpace X := ⊥
  letI : DiscreteTopology X := ⟨rfl⟩
  refine MetricSpace.ofDistTopology (fun x y => (Γ.dist x y : ℝ))
    (fun x => by simp) (fun x y => by rw [SimpleGraph.dist_comm])
    (fun x y z => by exact_mod_cast hΓ.dist_triangle (u := x) (v := y) (w := z))
    (by
      intro s
      constructor
      · intro _ x hx
        refine ⟨1, zero_lt_one, fun y hy => ?_⟩
        have hd : Γ.dist x y < 1 := by exact_mod_cast hy
        have he : x = y := hΓ.dist_eq_zero_iff.mp (by omega)
        exact he ▸ hx
      · intro _
        exact isOpen_discrete s)
    (fun x y h => hΓ.dist_eq_zero_iff.mp (by exact_mod_cast h))

theorem transferGraphMetric_discrete :
    letI := transferGraphMetric Γ hΓ
    DiscreteTopology X := by
  let := transferGraphMetric Γ hΓ
  constructor
  rfl

omit [MulAction.IsPretransitive G X] in
theorem transferGraphMetric_isometric
    (hadj : ∀ (g : G) (x y : X), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y) :
    letI := transferGraphMetric Γ hΓ
    IsIsometricSMul G X := by
  let := transferGraphMetric Γ hΓ
  exact ⟨fun g => Isometry.of_dist_eq fun x y => by
    change (Γ.dist (g • x) (g • y) : ℝ) = Γ.dist x y
    rw [Bost.Graph.graph_dist_smul hΓ hadj g x y]⟩

theorem transferGraphMetric_growth (o : X) (hfinite : ∀ x, (Γ.neighborSet x).Finite)
    (hadj : ∀ (g : G) (x y : X), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y) :
    letI := transferGraphMetric Γ hΓ
    ∃ C₀ : ℝ, GrowthBound X C₀ := by
  classical
  let := transferGraphMetric Γ hΓ
  let F : X → Finset X := fun x => insert x (hfinite x).toFinset
  let d := (F o).card
  have hd : 1 ≤ d := Finset.card_pos.mpr ⟨o, Finset.mem_insert_self ..⟩
  have hF {x y : X} : x = y ∨ Γ.Adj x y → y ∈ F x := by
    rintro (rfl | h)
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem ((hfinite _).mem_toFinset.mpr h)
  have hcard (x : X) : (F x).card ≤ d := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G o x
    apply Finset.card_le_card_of_injOn (fun y => g⁻¹ • y)
    · intro y hy
      have hx : g⁻¹ • x = o := by rw [← hg, inv_smul_smul]
      have h : x = y ∨ Γ.Adj x y := by
        rcases Finset.mem_insert.mp hy with h|h
        · exact Or.inl h.symm
        · exact Or.inr ((hfinite x).mem_toFinset.mp h)
      apply hF
      rcases h with rfl|h
      · exact Or.inl hx.symm
      · exact Or.inr (hx ▸ (hadj g⁻¹ _ _).2 h)
    · exact (MulAction.injective _).injOn
  refine ⟨2 * Real.log d, fun x R hR => ?_⟩
  let n := ⌈R⌉₊
  have hsub : closedBall x R ⊆ (Bost.Analytic.CosetGraph.walkBall F n x : Set X) := by
    intro y hy
    obtain ⟨p, hp⟩ := hΓ.exists_walk_length_eq_dist x y
    have hle := (Metric.mem_closedBall.mp hy).trans (Nat.le_ceil R)
    change (Γ.dist y x : ℝ) ≤ (n : ℝ) at hle
    rw [SimpleGraph.dist_comm] at hle
    exact Bost.Analytic.CosetGraph.mem_walkBall_of_length_le Γ F hF p (by rw [hp]; exact_mod_cast hle)
  let T := Bost.Analytic.CosetGraph.walkBall F n x
  have hf : (closedBall x R).Finite := T.finite_toSet.subset hsub
  have hc : (closedBall x R).ncard ≤ d ^ n := (Set.ncard_le_ncard hsub T.finite_toSet).trans
    (by simpa [T] using Bost.Analytic.CosetGraph.card_walkBall_le F d hcard n x)
  have hpos : 0 < (closedBall x R).ncard :=
    (Set.ncard_pos hf).mpr ⟨x, mem_closedBall_self (by linarith)⟩
  refine ⟨hf, ?_⟩
  have hn : (n : ℝ) ≤ 2*R := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ R by linarith)
    linarith
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  calc Real.log ((closedBall x R).ncard : ℝ) ≤ Real.log ((d : ℝ)^n) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hc)
    _ = (n : ℝ) * Real.log d := by rw [Real.log_pow]
    _ ≤ 2 * Real.log d * R := by
      calc (n : ℝ) * Real.log d ≤ (2*R)*Real.log d := mul_le_mul_of_nonneg_right hn (Real.log_nonneg hd')
        _ = _ := by ring

end Graph

section Moments

variable {G : Type*} {A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A] (α : IsometricAction ℂ G A) [α.StronglyContinuous]
  (μ : Measure G) [IsMulLeftInvariant μ] [SigmaFinite μ]

omit [IsScalarTower ℝ ℂ A] in
omit [T2Space G] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem integrable_densityMatrix_of_entries {d : ℕ} (p : Matrix (Fin d) (Fin d) (Bost.Statement.TransferAlgebra α μ))
    (ell : G → ℝ) (hell : Measurable ell) (a : ℝ) (h : ∀ i j,
      Integrable (fun g => Real.exp (a * ell g) * ‖(ofLp (p i j)).snd g‖) μ) :
    Integrable (fun g => Real.exp (a * ell g) * ‖densityMatrix α p g‖) μ := by
  have hsum : Integrable (fun g => ∑ i, ∑ j, Real.exp (a * ell g) * ‖(ofLp (p i j)).snd g‖) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j
  have hden : StronglyMeasurable (densityMatrix α p) :=
    Bost.Bounds.stronglyMeasurable_matrix fun i j => (Lp.stronglyMeasurable ((ofLp (p i j)).snd))
  have hmeas : AEStronglyMeasurable (fun g => Real.exp (a*ell g) * ‖densityMatrix α p g‖) μ :=
    ((Real.continuous_exp.measurable.comp (hell.const_mul a)).stronglyMeasurable.mul hden.norm).aestronglyMeasurable
  refine hsum.mono' hmeas (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Real.exp (a * ell g) * ‖densityMatrix α p g‖ ≤
      Real.exp (a * ell g) * ∑ i, ∑ j, ‖densityMatrix α p g i j‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        exact (by simpa only [NNReal.coe_sum, coe_nnnorm] using
          (NNReal.coe_le_coe.mpr (nnnorm_matrix_le_sum (densityMatrix α p g))))
    _ = ∑ i, ∑ j, Real.exp (a * ell g) * ‖(ofLp (p i j)).snd g‖ := by
      simp only [Finset.mul_sum]
      rfl

end Moments

end Bost.Index
