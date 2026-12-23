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

local instance inducedSkeletonLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedSkeletonSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance inducedSkeletonVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance inducedSkeletonSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

variable (B : Obj.{max u v} ℂ H) (hexH : PairExcision.{max u v,v} H)
  (hexG : PairExcision.{max u v,v} G)

theorem induction_incl (K : Complex G V) (n : ℕ) (j : ℤ)
    (x : (subgroupTheory E H (S := S) B hexH).total (K.skeleton n) j) :
    totalInduction.{u,v} H E (S := S) μ B (K.skeleton (n+1)) j
        ((subgroupTheory E H (S := S) B hexH).incl K n j x) =
      (theory E (S := S) (B.ind H) hexG).incl K n j
        (totalInduction.{u,v} H E (S := S) μ B (K.skeleton n) j x) := by
  refine (congrArg ((system E (S := S) (faceType (K.skeleton (n+1)))).post
    (indCoefficient H μ B j).hom) (levelMap_restriction.{u,v} H E (S := S) μ
      (Φ := (faceType (K.skeleton (n+1))).restrict H) (Ψ := faceType (K.skeleton (n+1)))
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) (Stratum.ofSubgroup K n H).small_sub
      (Stratum.ofComplex K n).small_sub (coefficient B j)
      (quotient_closed (E.restrict H) (Stratum.ofSubgroup K n H))
      (quotient_closed E (Stratum.ofComplex K n)) x)).trans ?_
  exact (second_post E _ (indCoefficient H μ B j).hom _).symm

theorem induction_res (K : Complex G V) (n : ℕ) (j : ℤ)
    (x : (subgroupTheory E H (S := S) B hexH).total (K.skeleton (n+1)) j) :
    cellInduction.{u,v} H E (S := S) μ B (K.topCells n) j
        ((subgroupTheory E H (S := S) B hexH).res K n j x) =
      (theory E (S := S) (B.ind H) hexG).res K n j
        (totalInduction.{u,v} H E (S := S) μ B (K.skeleton (n+1)) j x) := by
  refine (DFunLike.congr_fun (cellInduction_eq.{u,v} H E (S := S) μ B
    (topCells_invariant K n) j) _).trans ?_
  refine (congrArg ((system E (S := S) (coreType (G := G) (K.topCells n))).post
    (indCoefficient H μ B j).hom) (levelMap_extension.{u,v} H E (S := S) μ
      (Φ := (faceType (K.skeleton (n+1))).restrict H) (Ψ := faceType (K.skeleton (n+1)))
      (fun _ => Iff.rfl) (coreType_subgroup H (topCells_invariant K n))
      (Stratum.ofSubgroup K n H).top_sub (Stratum.ofComplex K n).top_sub (coefficient B j)
      (cells_open (E.restrict H) (Stratum.ofSubgroup K n H))
      (cells_open E (Stratum.ofComplex K n)) x)).trans ?_
  exact (second_post E _ (indCoefficient H μ B j).hom _).symm

theorem induction_bd (K : Complex G V) (n : ℕ) (j : ℤ)
    (x : (subgroupTheory E H (S := S) B hexH).cells (K.topCells n) j) :
    totalInduction.{u,v} H E (S := S) μ B (K.skeleton n) (j+1)
        ((subgroupTheory E H (S := S) B hexH).bd K n j x) =
      (theory E (S := S) (B.ind H) hexG).bd K n j
        (cellInduction.{u,v} H E (S := S) μ B (K.topCells n) j x) := by
  refine Eq.trans ?_ (congrArg ((theory E (S := S) (B.ind H) hexG).bd K n j)
    (DFunLike.congr_fun (cellInduction_eq.{u,v} H E (S := S) μ B
      (topCells_invariant K n) j) x)).symm
  exact levelMap_boundary.{u,v} H E (S := S) μ (Stratum.ofSubgroup K n H)
    (Stratum.ofComplex K n) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (coreType_subgroup H (topCells_invariant K n)) B hexH hexG j x

end Bost.Simplicial
