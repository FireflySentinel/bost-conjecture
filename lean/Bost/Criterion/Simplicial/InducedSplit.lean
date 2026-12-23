module

public import Bost.Criterion.Simplicial.InducedCells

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

local instance inducedSplitLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedSplitSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance inducedSplitVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance inducedSplitSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

variable (B : Obj.{max u v} ℂ H) (hexH : PairExcision.{max u v,v} H)
  (hexG : PairExcision.{max u v,v} G)

theorem induction_split (n : ℕ) (P Q : Set (Finset V)) (cP : ∀ s ∈ P, s.card = n + 1)
    (cQ : ∀ s ∈ Q, s.card = n + 1) (hd : Disjoint P Q) (hP : InvariantCells G P)
    (hQ : InvariantCells G Q) (j : ℤ)
    (x : (subgroupTheory E H (S := S) B hexH).cells (P ∪ Q) j) :
    (theory E (S := S) (B.ind H) hexG).split n P Q cP cQ hd hP hQ j
        (cellInduction.{u,v} H E (S := S) μ B (P ∪ Q) j x) =
      (cellInduction.{u,v} H E (S := S) μ B P j
          ((subgroupTheory E H (S := S) B hexH).split n P Q cP cQ hd hP hQ j x).1,
        cellInduction.{u,v} H E (S := S) μ B Q j
          ((subgroupTheory E H (S := S) B hexH).split n P Q cP cQ hd hP hQ j x).2) := by
  have hU : InvariantCells G (P ∪ Q) := fun g s hs => hs.imp (hP g s) (hQ g s)
  have hPH : InvariantCells H P := fun g s hs => hP (g : G) s hs
  have hQH : InvariantCells H Q := fun g s hs => hQ (g : G) s hs
  have e := DFunLike.congr_fun (cellInduction_eq.{u,v} H E (S := S) μ B hU j) x
  have l : (coreType (G := H) P).set ⊆ (coreType (G := H) (P ∪ Q)).set :=
    core_left (G := H) hPH hQH n cP cQ
  have r : (coreType (G := H) Q).set ⊆ (coreType (G := H) (P ∪ Q)).set :=
    core_right (G := H) hPH hQH n cP cQ
  have lG := core_left (G := G) hP hQ n cP cQ
  have rG := core_right (G := G) hP hQ n cP cQ
  have kU : ∀ s ∈ (coreType (G := H) (P ∪ Q)).set, s.card = n + 1 := by
    rw [core_union (G := H) hPH hQH n cP cQ]
    exact fun s h => h.elim (cP s) (cQ s)
  have kG : ∀ s ∈ (coreType (G := G) (P ∪ Q)).set, s.card = n + 1 := by
    rw [core_union (G := G) hP hQ n cP cQ]
    exact fun s h => h.elim (cP s) (cQ s)
  have oPH (X : Total (G := H) (E.restrict H) (S := S)) :=
    open_part (E.restrict H) n l (by rwa [coreType_set (G := H) hPH n cP]) kU X
  have oQH (X : Total (G := H) (E.restrict H) (S := S)) :=
    open_part (E.restrict H) n r (by rwa [coreType_set (G := H) hQH n cQ]) kU X
  have oPG (Z : Total (G := G) E (S := S)) :=
    open_part E n lG (by rwa [coreType_set (G := G) hP n cP]) kG Z
  have oQG (Z : Total (G := G) E (S := S)) :=
    open_part E n rG (by rwa [coreType_set (G := G) hQ n cQ]) kG Z
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (DFunLike.congr_fun (cellInduction_eq.{u,v} H E (S := S) μ B hP j) _).symm
    refine (congrArg (fun z => ((theory E (S := S) (B.ind H) hexG).split n P Q cP cQ hd hP hQ j
      z).1) e).trans ?_
    refine (second_post E _ (indCoefficient H μ B j).hom _).trans ?_
    exact congrArg ((system E (S := S) (coreType (G := G) P)).post (indCoefficient H μ B j).hom)
      (levelMap_extension.{u,v} H E (S := S) μ (coreType_subgroup H hU) (coreType_subgroup H hP)
        l lG (coefficient B j) oPH oPG x).symm
  · refine Eq.trans ?_ (DFunLike.congr_fun (cellInduction_eq.{u,v} H E (S := S) μ B hQ j) _).symm
    refine (congrArg (fun z => ((theory E (S := S) (B.ind H) hexG).split n P Q cP cQ hd hP hQ j
      z).2) e).trans ?_
    refine (second_post E _ (indCoefficient H μ B j).hom _).trans ?_
    exact congrArg ((system E (S := S) (coreType (G := G) Q)).post (indCoefficient H μ B j).hom)
      (levelMap_extension.{u,v} H E (S := S) μ (coreType_subgroup H hU) (coreType_subgroup H hQ)
        r rG (coefficient B j) oQH oQG x).symm

end Bost.Simplicial
