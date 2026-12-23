module

public import Bost.Criterion.Haar.GreenEquiv
public import Bost.Criterion.Haar.GreenEquivSubClass
public import Bost.Criterion.Haar.GreenCornerSub
public import Bost.Criterion.Haar.GreenLinkingPartialIsometry

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
  TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

theorem addEquiv_symm_chain {B C D E : Type*} [Add B] [Add C] [Add D] [Add E] (r : B ≃+ C)
    (k : C ≃+ D) (s : E ≃+ D) (b : B) (a : C) (d : D) (hb : b = r.symm a) (hk : k a = d) :
    s.symm (k (r b)) = s.symm d := by
  rw [hb, r.apply_symm_apply, hk]

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor

attribute [local irreducible] Bost.Criterion.Haar.Green.SubK Bost.Criterion.Haar.Green.subKGroup
  Bost.Criterion.Haar.Green.subKClass Bost.Criterion.Haar.Green.subCornerK
  Bost.Criterion.Haar.Green.reducedSubEquiv Bost.Criterion.Haar.lift Bost.Criterion.Haar.reducedLift
  Bost.LocallyCompact.faithfulCoefficientHilbert Bost.LocallyCompact.faithfulCoefficientRepresentation

local instance partialIsometryCountableSubgroup {G : Type v} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (L : Subgroup G) : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance partialIsometrySeparable {H : Type v} [Group H] [TopologicalSpace H]
    (B : Obj.{max u v} ℂ H) : SeparableSpace B.alg.carrier := B.admissible.2.2

theorem greenCornerK_idempotent_of_vector {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] {D : Type (max u v)} [NonUnitalCStarAlgebra D]
    (β : IsometricAction ℂ L D) [β.PreservesStar] [β.StronglyContinuous] [SeparableSpace D]
    [SeparableSpace (Induced L β)] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    (q : UniversalReducedHaarCrossedProduct β ν) (hq : q * q = q)
    (g : HaarCrossedProduct (inducedAction L β) μ)
    (hp : universalRegularHaarComparison (inducedAction L β) μ g *
        universalRegularHaarComparison (inducedAction L β) μ g =
      universalRegularHaarComparison (inducedAction L β) μ g)
    (y : Lp (faithfulCoefficientHilbert D).Carrier 2 ν →L[ℂ]
      Lp (faithfulCoefficientHilbert D).Carrier 2 μ)
    (hy : y ∈ vectorSpace μ L ν β (faithfulCoefficientRepresentation D))
    (hsource : (adjoint y).comp y = q.val)
    (hrange : y.comp (adjoint y) =
      inducedIntegrated μ L β (faithfulCoefficientRepresentation D) g) :
    letI := subKGroup.{max u v} (UniversalReducedHaarCrossedProduct β ν) isClosed_closure
    letI := subKGroup.{max u v}
      (UniversalReducedHaarCrossedProduct (inducedAction L β) μ) isClosed_closure
    greenCornerK.{u, v} μ L ν β
        (subKClass (UniversalReducedHaarCrossedProduct β ν) isClosed_closure q hq) =
      subKClass (UniversalReducedHaarCrossedProduct (inducedAction L β) μ) isClosed_closure
        (universalRegularHaarComparison (inducedAction L β) μ g) hp := by
  exact (exists_linking_partialIsometry.{u, v} μ L ν β q g y hy hsource hrange).elim fun w h =>
    subCornerK_idempotent.{max u v}
      (UniversalReducedHaarCrossedProduct β ν) isClosed_closure
      (UniversalReducedHaarCrossedProduct (inducedAction L β) μ) isClosed_closure
      (baseEmbeddingOf.{u, v} μ L ν β) (inducedEmbeddingOf.{u, v} μ L ν β)
      (kmap_baseEmbeddingOf_bijective.{u, v} μ L ν β)
      (kmap_inducedEmbeddingOf_bijective.{u, v} μ L ν β)
      q hq (universalRegularHaarComparison (inducedAction L β) μ g) hp w h.1 h.2.1 h.2.2

theorem greenEquiv_idempotent_of_vector {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    (L : Subgroup G) [IsClosed (L : Set G)] [CompactSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    (B : Obj.{max u v} ℂ L) (x : (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj B)
    (q : UniversalReducedHaarCrossedProduct B.alg.action ν) (hq : q * q = q)
    (hx : (reducedComparisonNat.{max u v, v} ν 0).app B x =
      reducedIdemClass.{max u v, v} ν B q hq)
    (g : HaarCrossedProduct (inducedAction L B.alg.action) μ) (_hg : g * g = g)
    (hp : universalRegularHaarComparison (inducedAction L B.alg.action) μ g *
        universalRegularHaarComparison (inducedAction L B.alg.action) μ g =
      universalRegularHaarComparison (inducedAction L B.alg.action) μ g)
    (y : Lp (faithfulCoefficientHilbert B.alg.carrier).Carrier 2 ν →L[ℂ]
      Lp (faithfulCoefficientHilbert B.alg.carrier).Carrier 2 μ)
    (hy : y ∈ vectorSpace μ L ν B.alg.action (faithfulCoefficientRepresentation B.alg.carrier))
    (hsource : (adjoint y).comp y = q.val)
    (hrange : y.comp (adjoint y) =
      inducedIntegrated μ L B.alg.action (faithfulCoefficientRepresentation B.alg.carrier) g) :
    greenEquiv.{u, v} μ L ν B x =
      reducedIdemClass.{max u v, v} μ (B.ind.{u, v} L)
        (universalRegularHaarComparison (inducedAction L B.alg.action) μ g) hp := by
  let : SeparableSpace (Induced L B.alg.action) := (B.ind.{u, v} L).admissible.2.2
  let := subKGroup.{max u v} (UniversalReducedHaarCrossedProduct B.alg.action ν) isClosed_closure
  let := subKGroup.{max u v} (UniversalReducedHaarCrossedProduct (B.ind.{u, v} L).alg.action μ)
    isClosed_closure
  let := subKGroup.{max u v}
    (UniversalReducedHaarCrossedProduct (inducedAction L B.alg.action) μ) isClosed_closure
  have hk := greenCornerK_idempotent_of_vector.{u, v} μ L ν B.alg.action q hq g hp y hy hsource
    hrange
  exact (greenEquiv_apply.{u, v} μ L ν B x).trans
    (addEquiv_symm_chain _ _ _ _ _ _ hx hk)

end Bost.Criterion.Haar.Green
