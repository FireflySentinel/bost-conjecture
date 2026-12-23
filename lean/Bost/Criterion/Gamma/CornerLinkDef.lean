module

public import Bost.Criterion.Gamma.CornerObject
public import Bost.Criterion.Gamma.KKClass

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace TensorProduct CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.Group KK.External Haar KK.Factorization
  Criterion.Universal OAI.WeakPureInfiniteness

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] reducedTrivialObj OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y)

local instance cornerLinkOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _

local instance cornerLinkStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

local instance cornerLinkFact : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩

def linkModule : EquivariantHilbertModule.{max u v} D.alg.action :=
  Regular.genericModule D (Regular.coeffModule μ D) (Regular.act μ D) (Regular.actCLM_one μ D)
    (Regular.actCLM_mul μ D) (Regular.equivariant μ D).act_right (Regular.equivariant μ D).act_inner

local instance linkModuleContinuous : (linkModule μ D).StronglyContinuous :=
  ⟨Regular.continuous_act μ D⟩

def linkAction : ((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)).alg.carrier →⋆ₙₐ[ℂ]
    (linkModule μ D).hilbert.adjointable :=
  moduleLift (Regular.coeffModule μ D) (Regular.centralRepresentation μ D θ)
    (Regular.objRepresentation μ D) (Regular.objRepresentation_commute μ D θ)

omit [ProperSMul G S] in
theorem linkAction_bound (z) : ‖linkAction μ D Y θ z‖ ≤ ‖z‖ :=
  NonUnitalStarAlgHom.norm_apply_le _ z

omit [ProperSMul G S] in
theorem linkAction_equivariant (g : G) (z) :
    (linkModule μ D).translate g (linkAction μ D Y θ z) =
      linkAction μ D Y θ (((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)).alg.action g z) := by
  have : (Analytic.zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ)).PreservesStar :=
    Statement.functionAlgebra_preservesStar Y
  refine Subtype.ext (Regular.moduleLift_equivariant (Regular.coeffModule μ D) (Regular.centralRepresentation μ D θ)
    (Regular.objRepresentation μ D) (Regular.objRepresentation_commute μ D θ)
    (Analytic.zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ))
    (reducedTrivialObj μ G D).alg.action (Regular.reducedTrivialObj_action μ D) g
    ((linkModule μ D).translateMap g)
    (fun f x => ContinuousLinearMap.ext (Regular.act_central_mul μ D Y θ g f x)) z)

theorem linkAction_compact (z) :
    (linkAction μ D Y θ z).val ∈ (linkModule μ D).hilbert.compactOperators := by
  have hcl : IsClosed ((Regular.coeffModule μ D).compactOperators :
      Set ((Regular.coeffModule μ D).V →L[ℂ] (Regular.coeffModule μ D).V)) :=
    Submodule.isClosed_topologicalClosure _
  exact Regular.moduleLift_compact (Regular.coeffModule μ D) (Regular.centralRepresentation μ D θ)
    (Regular.objRepresentation μ D) (Regular.objRepresentation_commute μ D θ)
    (Regular.coeffModule μ D).compactOperators hcl (Regular.compact_central_mul μ D Y θ) z

def linkData : CornerData D :=
  linkCorner (X := (spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)) (linkModule μ D)
    (Regular.countablyGenerated_coeffModule μ D) (linkAction μ D Y θ) (linkAction_bound μ D Y θ)
    (linkAction_equivariant μ D Y θ) (linkAction_compact μ D Y θ)

abbrev linkObj : Obj.{max u v} ℂ G := compactObj (linkData μ D Y θ).E

def linkInclusion : EquivHom D (linkObj μ D Y θ) := (linkData μ D Y θ).corner

def linkPush : EquivHom ((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)) (linkObj μ D Y θ) :=
  linkHom (X := (spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)) (linkModule μ D)
    (Regular.countablyGenerated_coeffModule μ D) (linkAction μ D Y θ) (linkAction_bound μ D Y θ)
    (linkAction_equivariant μ D Y θ) (linkAction_compact μ D Y θ)

end Bost.Criterion.Gamma
