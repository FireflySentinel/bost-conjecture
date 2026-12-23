module

public import Bost.Criterion.Simplicial.InducedSkeleton
public import Bost.Criterion.Simplicial.InducedSplit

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

local instance theorem22LocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance theorem22SecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance theorem22Vertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance theorem22Space : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

variable (B : Obj.{max u v} ℂ H) (hexH : PairExcision.{max u v,v} H)
  (hexG : PairExcision.{max u v,v} G)

def subgroupInduction :
    SkeletalTransformation (subgroupTheory E H (S := S) B hexH)
      (theory E (S := S) (B.ind H) hexG) where
  total K j := totalInduction.{u,v} H E (S := S) μ B K j
  cells P j := cellInduction.{u,v} H E (S := S) μ B P j
  incl_comm := induction_incl.{u,v} H E (S := S) μ B hexH hexG
  res_comm := induction_res.{u,v} H E (S := S) μ B hexH hexG
  bd_comm := induction_bd.{u,v} H E (S := S) μ B hexH hexG
  split_comm n P Q cP cQ hd hP hQ j x :=
    induction_split.{u,v} H E (S := S) μ B hexH hexG n P Q cP cQ hd hP hQ j x

end Bost.Simplicial
