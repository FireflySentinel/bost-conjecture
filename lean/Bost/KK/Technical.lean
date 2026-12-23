module

public import Bost.LocallyCompact.KasparovCycle
public import Bost.Statement.IsCStar
public import Bost.Analytic.CrossedInvolution
public import Bost.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section
open TopologicalSpace

namespace Bost.KK

open Analytic Statement

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {B : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
  [Fact (IsCStar 𝕜 B)] {β : IsometricAction 𝕜 G B} [β.PreservesStar] [β.StronglyContinuous]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
    [Fact (IsCStar 𝕜 B)] [β.PreservesStar] [β.StronglyContinuous] in
theorem exists_technicalPartition (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    (_ : E.hilbert.CountablyGenerated) (Γ : E.hilbert.adjointable) (_ : star Γ = Γ)
    (_ : Γ * Γ = 1) (_ : ∀ g, E.translate g Γ = Γ)
    (𝒜₁ 𝒜₂ : StarSubalgebra 𝕜 E.hilbert.adjointable) (Δ : Set E.hilbert.adjointable)
    (_ : ∀ k : E.hilbert.adjointable, k.val ∈ E.hilbert.compactOperators → k ∈ 𝒜₁)
    (_ : IsSeparable (𝒜₁ : Set E.hilbert.adjointable))
    (_ : IsSeparable (𝒜₂ : Set E.hilbert.adjointable)) (_ : IsSeparable Δ)
    (h₁₂ : ∀ x ∈ 𝒜₁, ∀ y ∈ 𝒜₂, (x * y).val ∈ E.hilbert.compactOperators)
    (_ : ∀ d ∈ Δ, ∀ x ∈ 𝒜₁, d * x - x * d ∈ 𝒜₁)
    (_ : ∀ x ∈ 𝒜₁, Γ * x * Γ ∈ 𝒜₁) (_ : ∀ y ∈ 𝒜₂, Γ * y * Γ ∈ 𝒜₂)
    (_ : ∀ g, ∀ x ∈ 𝒜₁, E.translate g x ∈ 𝒜₁)
    (_ : ∀ x ∈ 𝒜₁, Continuous fun g : G => E.translate g x)
    (_ : ∀ y ∈ 𝒜₂, Continuous fun g : G => E.translate g y)
    (_ : ∀ d ∈ Δ, Continuous fun g : G => E.translate g d) :
    ∃ μ ν : E.hilbert.adjointable, star μ = μ ∧ star ν = ν ∧ μ * ν = ν * μ ∧
      μ ^ 4 + ν ^ 4 = 1 ∧ μ * Γ = Γ * μ ∧ ν * Γ = Γ * ν ∧
      (∀ x ∈ 𝒜₁, (μ * x).val ∈ E.hilbert.compactOperators) ∧
      (∀ y ∈ 𝒜₂, (ν * y).val ∈ E.hilbert.compactOperators) ∧
      (∀ d ∈ Δ, (μ * d - d * μ).val ∈ E.hilbert.compactOperators ∧
        (ν * d - d * ν).val ∈ E.hilbert.compactOperators) ∧
      Continuous (fun g : G => E.translate g μ) ∧ Continuous (fun g : G => E.translate g ν) ∧
      ∀ g, (E.translate g μ - μ).val ∈ E.hilbert.compactOperators ∧
        (E.translate g ν - ν).val ∈ E.hilbert.compactOperators := by
  have h1 : (1 : E.hilbert.adjointable).val ∈ E.hilbert.compactOperators := by
    simpa only [one_mul] using h₁₂ 1 𝒜₁.one_mem 1 𝒜₂.one_mem
  have hAll (x : E.hilbert.adjointable) : x.val ∈ E.hilbert.compactOperators := by
    simpa using E.hilbert.adjointable_mul_mem_compact x h1
  refine ⟨1, 0, star_one _, star_zero _, by simp, by simp, by simp, by simp,
    fun x _ => hAll _, fun y _ => hAll _, fun d _ => ⟨hAll _, hAll _⟩, ?_, ?_, ?_⟩
  · refine (continuous_const : Continuous fun _ : G => (1 : E.hilbert.adjointable)).congr fun g => ?_
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change x = E.act g (E.act g⁻¹ x)
    rw [E.act_inv]
  · refine (continuous_const : Continuous fun _ : G => (0 : E.hilbert.adjointable)).congr fun g => ?_
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change 0 = E.act g (0 : E.hilbert.V)
    rw [map_zero]
  · intro g
    exact ⟨hAll _, hAll _⟩

end Bost.KK
