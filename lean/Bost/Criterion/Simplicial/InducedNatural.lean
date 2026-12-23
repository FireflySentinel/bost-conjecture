module

public import Bost.Criterion.Simplicial.InducedLevel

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

local instance inducedNaturalLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedNaturalSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance inducedNaturalVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance inducedNaturalSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

section Natural

variable {Φ Φ' : CellType H V} {Ψ Ψ' : CellType G V} (hs : ∀ s, s ∈ Φ.set ↔ s ∈ Ψ.set)
  (hs' : ∀ s, s ∈ Φ'.set ↔ s ∈ Ψ'.set) (hH' : Φ'.set ⊆ Φ.set) (hG : Ψ'.set ⊆ Ψ.set)
  (M : Stabilized.{max u v,v} (G := H))

theorem satHom_restriction
    (cH : ∀ X : Total (G := H) (E.restrict H) (S := S),
      IsClosedEmbedding (cellMap (E.restrict H) X hH'))
    (cG : ∀ Z : Total (G := G) E (S := S), IsClosedEmbedding (cellMap E Z hG))
    (X : Total (G := H) (E.restrict H) (S := S))
    (a : (system (E.restrict H) (S := S) Φ').obj X ⟶ M) :
    satHom H E μ hs M X ((restriction (E.restrict H) hH' cH).app X ≫ a) =
      (restriction E hG cG).app (saturation H E X) ≫ satHom H E μ hs' M X a :=
  stage_square H μ (piecePull E H Φ Ψ hs X _ (saturation_spec H E X))
    (piecePull E H Φ' Ψ' hs' X _ (saturation_spec H E X))
    (closedRestrict (G := H) (cellMap (E.restrict H) X hH') (fun _ _ => rfl) (cH X))
    (closedRestrict (G := G) (cellMap E (saturation H E X) hG) (fun _ _ => rfl) (cG _))
    (piecePull_closed E H Φ Ψ hs X _ (saturation_spec H E X) hs' hH' hG (cH X) (cG _)) a

theorem satHom_extension
    (oH : ∀ X : Total (G := H) (E.restrict H) (S := S),
      IsOpenEmbedding (cellMap (E.restrict H) X hH'))
    (oG : ∀ Z : Total (G := G) E (S := S), IsOpenEmbedding (cellMap E Z hG))
    (X : Total (G := H) (E.restrict H) (S := S))
    (a : (system (E.restrict H) (S := S) Φ).obj X ⟶ M) :
    satHom H E μ hs' M X ((extension (E.restrict H) hH' oH).app X ≫ a) =
      (extension E hG oG).app (saturation H E X) ≫ satHom H E μ hs M X a :=
  stage_square H μ (piecePull E H Φ' Ψ' hs' X _ (saturation_spec H E X))
    (piecePull E H Φ Ψ hs X _ (saturation_spec H E X))
    (openExtend (G := H) (cellMap (E.restrict H) X hH') (fun _ _ => rfl) (oH X))
    (openExtend (G := G) (cellMap E (saturation H E X) hG) (fun _ _ => rfl) (oG _))
    (piecePull_open E H Φ Ψ hs X _ (saturation_spec H E X) hs' hH' hG (oH X) (oG _)) a

end Natural

end Bost.Simplicial
