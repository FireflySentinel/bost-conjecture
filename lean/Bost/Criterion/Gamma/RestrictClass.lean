module

public import Bost.Criterion.Gamma.RestrictData
public import Bost.Criterion.Gamma.RestrictCongr

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.External Haar Criterion.Haar

universe u v

attribute [local irreducible] reducedTrivialObj OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y W : CocompactSubspace G S) (θ : CentralAction D Y) (θ' : CentralAction D W)

theorem descentKKClass_restrict (h : Y ≤ W)
    (hθ : ∀ a : C₀(W,ℂ), θ'.hom a = θ.hom (restrictStar Y W h a)) :
    ofHom (Obj.tensorRightHom (reducedTrivialObj μ G D) (restrict (𝕜 := ℂ) h)) ≫
      descentKKClass μ D Y θ = descentKKClass μ D W θ' :=
  (genericClass_restrict Y W (reducedTrivialObj μ G D) D (coeffModule μ D) (act μ D)
    (actCLM_one μ D) (actCLM_mul μ D) (equivariant μ D).act_right (equivariant μ D).act_inner
    (continuous_act μ D) (countablyGenerated_coeffModule μ D)
    (centralRepresentation μ D θ) (objRepresentation μ D) (objRepresentation_commute μ D θ)
    (reducedTrivialObj_action μ D) (act_central_mul μ D Y θ) (compact_central_mul μ D Y θ)
    (essential_central_mul μ D Y θ) h).trans
  (genericClass_congr W (reducedTrivialObj μ G D) D (coeffModule μ D) (act μ D)
    (actCLM_one μ D) (actCLM_mul μ D) (equivariant μ D).act_right (equivariant μ D).act_inner
    (continuous_act μ D) (countablyGenerated_coeffModule μ D) _ _
    (centralRepresentation_restrict μ D Y W θ θ' h hθ) (objRepresentation μ D) _
    (objRepresentation_commute μ D θ') (reducedTrivialObj_action μ D) _
    (act_central_mul μ D W θ') _ (compact_central_mul μ D W θ'))

end Bost.Criterion.Gamma.Regular
