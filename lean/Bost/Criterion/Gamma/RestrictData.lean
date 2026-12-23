module

public import Bost.Criterion.Gamma.KKClass
public import Bost.Criterion.Gamma.CentralEssential
public import Bost.Criterion.Gamma.GenericRestrict

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.External Haar Criterion.Haar

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y W : CocompactSubspace G S) (θ : CentralAction D Y) (θ' : CentralAction D W)

omit [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul G S]
    [ProperSMul G S] in
theorem essential_central_mul :
    Dense (Submodule.span ℂ {v : (coeffModule μ D).V | ∃ f x T,
      (centralRepresentation μ D θ f * objRepresentation μ D x).val T = v} :
        Set (coeffModule μ D).V) := by
  refine (dense_span_central_leftOp μ D θ).mono (Submodule.span_mono ?_)
  rintro _ ⟨f, x, T, rfl⟩
  exact ⟨f, x, T, rfl⟩

def restrictStar (h : Y ≤ W) : C₀(W,ℂ) →⋆ₙₐ[ℂ] C₀(Y,ℂ) :=
  (restrict (𝕜 := ℂ) (G := G) h).toHom

omit [SecondCountableTopology G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular]
    [SFinite μ] [ProperSMul G S] in
theorem centralRepresentation_restrict (h : Y ≤ W)
    (hθ : ∀ a : C₀(W,ℂ), θ'.hom a = θ.hom (restrictStar Y W h a)) :
    (centralRepresentation μ D θ).comp (restrictStar Y W h) = centralRepresentation μ D θ' :=
  NonUnitalStarAlgHom.ext fun a => congrArg (multiplyRepresentation μ D) (hθ a).symm

end Bost.Criterion.Gamma.Regular
