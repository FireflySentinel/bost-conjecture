module

public import Bost.Criterion.Simplicial.InducedColimit

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]

local instance inducedExtensionLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedExtensionSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance inducedExtensionVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance inducedExtensionSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

section Natural

variable {Φ Φ' : CellType H V} {Ψ Ψ' : CellType G V} (hs : ∀ s, s ∈ Φ.set ↔ s ∈ Ψ.set)
  (hs' : ∀ s, s ∈ Φ'.set ↔ s ∈ Ψ'.set) (hH' : Φ'.set ⊆ Φ.set) (hG : Ψ'.set ⊆ Ψ.set)
  (M : Stabilized.{max u v,v} (G := H))

theorem levelMap_extension
    (oH : ∀ X : Total (G := H) (E.restrict H) (S := S),
      IsOpenEmbedding (cellMap (E.restrict H) X hH'))
    (oG : ∀ Z : Total (G := G) E (S := S), IsOpenEmbedding (cellMap E Z hG))
    (x : (system (E.restrict H) (S := S) Φ).Colim M) :
    levelMap H E μ hs' M ((extension (E.restrict H) hH' oH).colim M x) =
      (extension E hG oG).colim ((indStab.{u,v} H μ).obj M) (levelMap H E μ hs M x) :=
  by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih X a =>
    rw [InverseSystem.Hom.colim_of,levelMap_of,levelMap_of,InverseSystem.Hom.colim_of,
      satHom_extension H E μ hs hs' hH' hG M oH oG]

end Natural

end Bost.Simplicial
