module

public import Bost.Criterion.Simplicial.InducedStage
public import Bost.Criterion.Simplicial.InducedRepresentative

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

local instance inducedBoundaryLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedBoundarySecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance inducedBoundaryVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance inducedBoundarySpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

section Boundary

variable (WH : Stratum H V) (WG : Stratum G V) (hb : ∀ s, s ∈ WH.big.set ↔ s ∈ WG.big.set)
  (hm : ∀ s, s ∈ WH.small.set ↔ s ∈ WG.small.set) (ht : ∀ s, s ∈ WH.top.set ↔ s ∈ WG.top.set)
  (B : Obj.{max u v} ℂ H) (hexH : PairExcision.{max u v,v} H)
  (hexG : PairExcision.{max u v,v} G)

include hb in
theorem levelMap_boundary (j : ℤ)
    (x : (system (E.restrict H) (S := S) WH.top).Colim (coefficient B j)) :
    (system E (S := S) WG.small).post (indCoefficient H μ B (j+1)).hom
        (levelMap.{u,v} H E (S := S) μ hm (coefficient B (j+1))
          (boundaryMap.{max u v,v} (E.restrict H) (S := S) B hexH WH j x)) =
      boundaryMap.{max u v,v} E (S := S) (B.ind H) hexG WG j
        ((system E (S := S) WG.top).post (indCoefficient H μ B j).hom
          (levelMap.{u,v} H E (S := S) μ ht (coefficient B j) x)) := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih X y =>
    rw [boundaryMap_of.{u,v} (E.restrict H) (T := S) B hexH WH,levelMap_of.{u,v},
      levelMap_of.{u,v},InverseSystem.post_of,InverseSystem.post_of,
      boundaryMap_of.{u,v} E (T := S) (B.ind H) hexG WG,
      satHom_boundary.{u,v} H E (S := S) μ WH WG hb hm ht B hexH hexG]

end Boundary

end Bost.Simplicial
