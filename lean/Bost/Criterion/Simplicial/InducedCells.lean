module

public import Bost.Criterion.Simplicial.InducedBoundary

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

local instance inducedCellsLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedCellsSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance inducedCellsVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance inducedCellsSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] hH [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] hc [MeasurableSpace H] [BorelSpace H] in
theorem coreType_subgroup {P : Set (Finset V)} (hP : InvariantCells G P) (s : Finset V) :
    s ∈ (coreType (G := H) P).set ↔ s ∈ (coreType (G := G) P).set := by
  have e : (fun t : Finset V => ∀ g : H, t.image (g • ·) ∈ P) =
      fun t : Finset V => ∀ g : G, t.image (g • ·) ∈ P := by
    funext t
    refine propext ⟨fun h g => hP g t ?_,fun h g => h (g : G)⟩
    have k : t.image ((1 : G) • ·) ∈ P := h 1
    rwa [image_one_smul] at k
  change Maximal (fun t : Finset V => ∀ g : H, t.image (g • ·) ∈ P) s ↔
    Maximal (fun t : Finset V => ∀ g : G, t.image (g • ·) ∈ P) s
  rw [e]

variable (B : Obj.{max u v} ℂ H) (hexH : PairExcision.{max u v,v} H)
  (hexG : PairExcision.{max u v,v} G)

def totalInduction (K : Complex G V) (j : ℤ) :
    (system (E.restrict H) (S := S) ((faceType K).restrict H)).Colim (coefficient B j) →+
      (system E (S := S) (faceType K)).Colim (coefficient (B.ind H) j) :=
  ((system E (S := S) (faceType K)).post (indCoefficient H μ B j).hom).comp
    (levelMap.{u,v} H E (S := S) μ (Φ := (faceType K).restrict H) (Ψ := faceType K) (fun _ => Iff.rfl)
      (coefficient B j))

def cellInduction (P : Set (Finset V)) (j : ℤ) :
    (system (E.restrict H) (S := S) (coreType (G := H) P)).Colim (coefficient B j) →+
      (system E (S := S) (coreType (G := G) P)).Colim (coefficient (B.ind H) j) :=
  if hP : InvariantCells G P then
    ((system E (S := S) (coreType (G := G) P)).post (indCoefficient H μ B j).hom).comp
      (levelMap.{u,v} H E (S := S) μ (coreType_subgroup H hP) (coefficient B j))
  else 0

omit [TopologicalSpace V] [DiscreteTopology V] [Countable V] [ContinuousSMul G V] in
theorem cellInduction_eq [TopologicalSpace V] [DiscreteTopology V] [Countable V]
    [ContinuousSMul G V] {P : Set (Finset V)} (hP : InvariantCells G P) (j : ℤ) :
    cellInduction H E μ B P j =
      ((system E (S := S) (coreType (G := G) P)).post (indCoefficient H μ B j).hom).comp
        (levelMap.{u,v} H E (S := S) μ (coreType_subgroup H hP) (coefficient B j)) :=
  dite_eq_left hP

end Bost.Simplicial
