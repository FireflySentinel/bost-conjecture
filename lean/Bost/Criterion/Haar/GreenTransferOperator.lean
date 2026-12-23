module

public import Bost.Criterion.Haar.GreenTransfer

@[expose] public noncomputable section

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor

open CategoryTheory MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
  TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra
  Topology ZeroAtInfty

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

local instance transferOpCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance transferOpLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

variable {B : Obj.{max u v} ℂ L} {K H : Type (max u v)}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : B.alg.carrier →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (π : B.alg.carrier →⋆ₙₐ[ℂ] (H →L[ℂ] H))
  (V : K →L[ℂ] H) (hV : ∀ d, V.comp (τ d) = (π d).comp V)
  (hV₁ : V.comp (adjoint V) = ContinuousLinearMap.id ℂ H)

def compressionOperator
    (z : LinkingSpace μ L ν (H := K) →L[ℂ] LinkingSpace μ L ν (H := K)) :
    LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H) :=
  (linkingForward μ L ν V).comp (z.comp (linkingBackward μ L ν V))

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] hL
  [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] in
theorem compressionOperator_smul (r : ℂ)
    (z : LinkingSpace μ L ν (H := K) →L[ℂ] LinkingSpace μ L ν (H := K)) :
    compressionOperator μ L ν V (r • z) = r • compressionOperator μ L ν V z := by
  unfold compressionOperator
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] hL
  [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] in
theorem compressionOperator_add
    (z w : LinkingSpace μ L ν (H := K) →L[ℂ] LinkingSpace μ L ν (H := K)) :
    compressionOperator μ L ν V (z + w) =
      compressionOperator μ L ν V z + compressionOperator μ L ν V w := by
  unfold compressionOperator
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] hL
  [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] in
theorem compressionOperator_zero : compressionOperator μ L ν V 0 = 0 := by
  unfold compressionOperator
  rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] hL
  [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] in
theorem compressionOperator_star
    (z : LinkingSpace μ L ν (H := K) →L[ℂ] LinkingSpace μ L ν (H := K)) :
    compressionOperator μ L ν V (star z) = star (compressionOperator μ L ν V z) := by
  unfold compressionOperator
  rw [star_eq_adjoint, star_eq_adjoint, adjoint_comp, adjoint_comp,
    ← adjoint_linkingForward μ L ν V, adjoint_adjoint, ContinuousLinearMap.comp_assoc]

include hV hV₁ in
omit hL in
theorem compressionOperator_mem
    (z : LinkingSpace μ L ν (H := K) →L[ℂ] LinkingSpace μ L ν (H := K))
    (hz : z ∈ linkingAlgebra μ L ν B.alg.action τ) :
    compressionOperator μ L ν V z ∈ linkingAlgebra μ L ν B.alg.action π :=
  (linking_compression μ L ν B.alg.action τ π V hV hV₁ ⟨z, hz⟩).1

include hV hV₁ in
omit hL in
theorem compressionOperator_mul
    (z : LinkingSpace μ L ν (H := K) →L[ℂ] LinkingSpace μ L ν (H := K))
    (_hz : z ∈ linkingAlgebra μ L ν B.alg.action τ)
    (w : LinkingSpace μ L ν (H := K) →L[ℂ] LinkingSpace μ L ν (H := K))
    (hw : w ∈ linkingAlgebra μ L ν B.alg.action τ) :
    compressionOperator μ L ν V (z * w) =
      compressionOperator μ L ν V z * compressionOperator μ L ν V w := by
  have h := (linking_compression μ L ν B.alg.action τ π V hV hV₁ ⟨w, hw⟩).2
  refine ContinuousLinearMap.ext fun y => ?_
  have hy := DFunLike.congr_fun h y
  change linkingForward μ L ν V (z (w (linkingBackward μ L ν V y))) =
    linkingForward μ L ν V (z (linkingBackward μ L ν V (linkingForward μ L ν V
      (w (linkingBackward μ L ν V y)))))
  exact congrArg (fun t => linkingForward μ L ν V (z t)) hy

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] hL
  [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] in
theorem compressionOperator_baseBlock (a : Lp K 2 ν →L[ℂ] Lp K 2 ν) :
    compressionOperator μ L ν V (baseBlock μ L ν a) =
      baseBlock μ L ν ((V.compLpL 2 ν).comp (a.comp ((adjoint V).compLpL 2 ν))) := by
  refine ContinuousLinearMap.ext fun y => ?_
  change linkingForward μ L ν V (leftInclusion (Lp K 2 ν) (Lp K 2 μ)
      (a (leftProjection (Lp K 2 ν) (Lp K 2 μ) (linkingBackward μ L ν V y)))) =
    leftInclusion (Lp H 2 ν) (Lp H 2 μ) (V.compLpL 2 ν (a ((adjoint V).compLpL 2 ν
      (leftProjection (Lp H 2 ν) (Lp H 2 μ) y))))
  rw [linkingBackward_left, linkingForward_inl]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] hL
  [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] in
theorem compressionOperator_inducedBlock (c : Lp K 2 μ →L[ℂ] Lp K 2 μ) :
    compressionOperator μ L ν V (inducedBlock μ L ν c) =
      inducedBlock μ L ν ((V.compLpL 2 μ).comp (c.comp ((adjoint V).compLpL 2 μ))) := by
  refine ContinuousLinearMap.ext fun y => ?_
  change linkingForward μ L ν V (rightInclusion (Lp K 2 ν) (Lp K 2 μ)
      (c (rightProjection (Lp K 2 ν) (Lp K 2 μ) (linkingBackward μ L ν V y)))) =
    rightInclusion (Lp H 2 ν) (Lp H 2 μ) (V.compLpL 2 μ (c ((adjoint V).compLpL 2 μ
      (rightProjection (Lp H 2 ν) (Lp H 2 μ) y))))
  rw [linkingBackward_right, linkingForward_inr]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] hL
  [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] in
theorem compressionOperator_vectorBlock (x : Lp K 2 ν →L[ℂ] Lp K 2 μ) :
    compressionOperator μ L ν V ((rightInclusion (Lp K 2 ν) (Lp K 2 μ)).comp
        (x.comp (leftProjection (Lp K 2 ν) (Lp K 2 μ)))) =
      (rightInclusion (Lp H 2 ν) (Lp H 2 μ)).comp
        (((V.compLpL 2 μ).comp (x.comp ((adjoint V).compLpL 2 ν))).comp
          (leftProjection (Lp H 2 ν) (Lp H 2 μ))) := by
  refine ContinuousLinearMap.ext fun y => ?_
  change linkingForward μ L ν V (rightInclusion (Lp K 2 ν) (Lp K 2 μ)
      (x (leftProjection (Lp K 2 ν) (Lp K 2 μ) (linkingBackward μ L ν V y)))) =
    rightInclusion (Lp H 2 ν) (Lp H 2 μ) (V.compLpL 2 μ (x ((adjoint V).compLpL 2 ν
      (leftProjection (Lp H 2 ν) (Lp H 2 μ) y))))
  rw [linkingBackward_left, linkingForward_inr]

end Bost.Criterion.Haar.Green
