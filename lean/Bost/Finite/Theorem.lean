module

public import Bost.Finite.Input
public import Bost.Statement.Theorems

@[expose] public section

noncomputable section
open Filter MeasureTheory Topology
open scoped NNReal

namespace Bost.Finite

open Bost.LocallyCompact Bost.Statement

universe u v w x

theorem continuousSMul_of_isOpen_stabilizer {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G X] [TopologicalSpace X] [DiscreteTopology X]
    (h : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G)) : ContinuousSMul G X := by
  refine ⟨continuous_discrete_rng.mpr fun y => ?_⟩
  have e : (fun q : G × X => q.1 • q.2) ⁻¹' {y} = ⋃ x : X, {g : G | g • x = y} ×ˢ {x} := by
    ext ⟨g, x⟩
    simp
  rw [e]
  refine isOpen_iUnion fun x => IsOpen.prod ?_ (isOpen_discrete _)
  by_cases hne : ∃ g₀ : G, g₀ • x = y
  · obtain ⟨g₀, hg₀⟩ := hne
    have e' : {g : G | g • x = y} = (fun g => g₀⁻¹ * g) ⁻¹' (MulAction.stabilizer G x : Set G) := by
      ext g
      simp [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hg₀]
    rw [e']
    exact (h x).preimage (continuous_const.mul continuous_id)
  · have e' : {g : G | g • x = y} = ∅ := by
      ext g
      simpa using fun hg => hne ⟨g, hg⟩
    rw [e']
    exact isOpen_empty

theorem transfer_of_supply {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {X : Type v} [MulAction G X] [TopologicalSpace X]
    [DiscreteTopology X] [ContinuousSMul G X] {A : Type w} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] {d : ℕ}
    (p : Matrix (Fin d) (Fin d) (TransferAlgebra α μ)) (hp : p * p = p)
    (Ω : ℕ → Type x) [∀ n, MeasurableSpace (Ω n)] [∀ n, MulAction G (Ω n)]
    (M ε : ℕ → ℝ≥0) (ρ r : ℕ → ℝ) (m : ℕ)
    (K : ∀ n, KernelData (X := X) (Ω n) p (M n) (ε n) (ρ n) (r n) m)
    {γ c s : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hs : 0 < s)
    (hM : ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ Real.exp (γ*n))
    (hε : ∀ᶠ n : ℕ in atTop, (ε n : ℝ) ≤ Real.exp (-c*(n:ℝ)^2))
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρ : ∀ᶠ n : ℕ in atTop, ρ n ≤ Real.exp (-(9*γ)*n))
    (hr0 : ∀ n, 0 < r n) (hr : ∀ᶠ n : ℕ in atTop, r n = (n:ℝ)^(-s))
    (z₀ : ProbabilityPosition X) (hz₀ : (Function.support z₀).ncard ≤ m) :
    ∃ (N : ℕ → ℕ) (a : ∀ n, Matrix (Fin (N n)) (Fin (N n)) (TransferAlgebra α μ))
      (z : ∀ n, Fin (N n) → X →₀ ℝ),
      (∀ n i, IsProbability (z n i)) ∧ (∃ K : ℕ, ∀ n i, (z n i).support.card ≤ K) ∧
      Tendsto (fun n => propagation (z n) (a n)) atTop (𝓝 0) ∧
      (∃ C : ℝ, ∀ᶠ n in atTop, matrixNorm (a n) ≤ Real.exp (C * n)) ∧
      (∀ c : ℝ, 0 < c → Tendsto (fun n => defect (a n) * Real.exp (c * n)) atTop (𝓝 0)) ∧
      ∀ᶠ n in atTop, ∃ h : idempotentCorrection (a n) * idempotentCorrection (a n) =
          idempotentCorrection (a n), ∃ r : ℕ,
        idempotentClass ℂ (idempotentCorrection (a n)) h = idempotentClass ℂ p hp +
          idempotentClass ℂ (1 : Matrix (Fin r) (Fin r) (TransferAlgebra α μ)) (mul_one 1) := by
  have H := transfer_of_kernels (G := G) (A := A) (X := X) (α := α) (μ := μ) Ω p hp M ε ρ r m K
    hγ hc hs hM hε hρ0 hρ hr0 hr z₀ hz₀
  obtain ⟨N, a, z, h1, h2, h3, h4, h5, h6⟩ := H
  refine ⟨N, a, z, h1, h2, h3, h4, h5, ?_⟩
  filter_upwards [h6] with n hn
  obtain ⟨h, r', hr'⟩ := hn
  refine ⟨h, r', ?_⟩
  exact hr'

end Bost.Finite
