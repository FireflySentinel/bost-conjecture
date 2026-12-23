module

public import Bost.Criterion.Haar.WeakVanishing
public import Bost.Statement.Fixed

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Paper

open KK Statement Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def WeaklyContractible {𝕜 : Type} [RCLike 𝕜] (N : Obj.{u} 𝕜 G) : Prop :=
  ∀ K : Subgroup G, IsCompact (K : Set G) → Subsingleton ((N.res K).Classes (N.res K))

theorem weaklyContractible_iff {𝕜 : Type} [RCLike 𝕜] (N : Obj.{u} 𝕜 G) :
    WeaklyContractible N ↔ MeyerNest.WeaklyContractible N := by
  constructor
  · intro h K hK
    let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
    exact (IsZero.iff_id_eq_zero _).mpr ((h K hK).elim _ _)
  · intro h K hK
    let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
    exact ⟨fun f g => (h K hK).eq_of_src f g⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

def WeakVanishing (μ : Measure G) [IsHaarMeasure μ] : Prop :=
  ∀ N : Obj.{u} ℂ G, WeaklyContractible N → vanishingK μ N.alg.action

theorem weakVanishing_iff :
    WeakVanishing.{u,v} μ ↔ WeakVanishingAt.{u,v} ℂ μ := by
  constructor
  · exact fun h N hN => h N ((weaklyContractible_iff N).mpr hN)
  · exact fun h N hN => h N ((weaklyContractible_iff N).mp hN)

end Bost.Paper
