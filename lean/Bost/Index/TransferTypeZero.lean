module

public import Bost.Index.Transfer
public import Bost.Index.Supply

@[expose] public section

noncomputable section
open Set Metric Filter MeasureTheory MeasureTheory.Measure Topology WithLp
open scoped Matrix.Norms.Operator NNReal

namespace Bost.Index

open Bost.LocallyCompact Bost.Bounds Bost.Statement Bost.Finite

universe u v w

section Moment

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] {X : Type v} [MulAction G X]
  {A : Type w} [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.StronglyContinuous] {d : ℕ}

private def TransferConclusion (p : Matrix (Fin d) (Fin d) (TransferAlgebra α μ)) (hp : p*p = p) : Prop :=
  ∃ (N : ℕ → ℕ) (a : ∀ n, Matrix (Fin (N n)) (Fin (N n)) (TransferAlgebra α μ))
    (z : ∀ n, Fin (N n) → X →₀ ℝ),
    (∀ n i, IsProbability (z n i)) ∧ (∃ K : ℕ, ∀ n i, (z n i).support.card ≤ K) ∧
    Tendsto (fun n => propagation (z n) (a n)) atTop (𝓝 0) ∧
    (∃ C : ℝ, ∀ᶠ n in atTop, matrixNorm (a n) ≤ Real.exp (C*n)) ∧
    (∀ c : ℝ, 0 < c → Tendsto (fun n => defect (a n) * Real.exp (c*n)) atTop (𝓝 0)) ∧
    ∀ᶠ n in atTop, ∃ h : idempotentCorrection (a n) * idempotentCorrection (a n) = idempotentCorrection (a n),
      ∃ r : ℕ, idempotentClass ℂ (idempotentCorrection (a n)) h = idempotentClass ℂ p hp +
        idempotentClass ℂ (1 : Matrix (Fin r) (Fin r) (TransferAlgebra α μ)) (mul_one 1)

private theorem pointPosition_support (o : X) [DecidableEq X] :
    (Function.support (pointPosition o)).ncard ≤ 1 := by
  have hsub : Function.support (pointPosition o) ⊆ {o} := by
    intro x hx
    by_contra h
    exact hx (ite_eq_right (by simpa using h))
  simpa using Set.ncard_le_ncard hsub (Set.finite_singleton o)

private theorem transfer_of_growth [MetricSpace X] [DiscreteTopology X] [ContinuousSMul G X]
    [IsIsometricSMul G X] [MulAction.IsPretransitive G X] [MeasurableSpace X] [BorelSpace X]
    [Countable X] [MeasurableSingletonClass X] {C₀ : ℝ} (hX : GrowthBound X C₀) (o : X)
    (p : Matrix (Fin d) (Fin d) (TransferAlgebra α μ)) (hp : p*p = p) {a : ℝ} (ha : 0 < a)
    (hMomentInt : Integrable (fun g => Real.exp (a*displacement o g)*‖densityMatrix α p g‖) μ) :
    TransferConclusion (X := X) μ α p hp := by
  classical
  choose σ hσ using fun x : X => MulAction.exists_smul_eq G o x
  let M := ‖scalarMatrix α p‖+(∫ g, Real.exp (a*displacement o g)*‖densityMatrix α p g‖ ∂μ)
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (integral_nonneg fun _ => by positivity)
  obtain ⟨m,Q,ε,ρ,r,γ,c,hm,hγ,hc,hK,hQ,hε,hρ0,hρ,hr0,hr⟩ :=
    kernelData_family (μ := μ) α hX o σ hσ p hp ha hM hMomentInt le_rfl
  let K (n : ℕ) : KernelData (X := X) (RowIndex o) p (Q n) (ε n) (ρ n) (r n) m := (hK n).some
  exact transfer_of_supply (G := G) (X := X) (A := A) μ α p hp (fun _ => RowIndex o) Q ε ρ r m K hγ hc
    (by norm_num : 0 < (1/32:ℝ)) hQ hε hρ0 hρ hr0 hr (pointPosition o) ((pointPosition_support o).trans hm)

end Moment

theorem transfer : TransferTheorem.{u,v,w} := by
  intro G _ _ _ _ _ _ _ _ μ _ X _ _ Γ hstab hΓ hfinite hadj o A _ _ α _ _ d p hp hpMoment
  classical
  let : MetricSpace X := transferGraphMetric Γ hΓ
  let : DiscreteTopology X := transferGraphMetric_discrete Γ hΓ
  let : IsIsometricSMul G X := transferGraphMetric_isometric Γ hΓ hadj
  let : ContinuousSMul G X := continuousSMul_of_isOpen_stabilizer hstab
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨C₀,hX⟩ := transferGraphMetric_growth Γ hΓ o hfinite hadj
  let : Countable X := hX.countable
  let : MeasurableSingletonClass X := inferInstance
  obtain ⟨a,ha,hentries⟩ := hpMoment
  have hd (g : G) : displacement o g = graphLength Γ o g := rfl
  have hMomentInt : Integrable (fun g => Real.exp (a*displacement o g)*‖densityMatrix α p g‖) μ :=
    integrable_densityMatrix_of_entries α μ p (displacement o) (measurable_displacement o) a
      (fun i j => by simpa only [hd] using hentries i j)
  exact transfer_of_growth μ α hX o p hp ha hMomentInt

end Bost.Index
