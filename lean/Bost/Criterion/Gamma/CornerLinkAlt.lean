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

theorem genericClass_eq_compactCycle {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
    (M : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier) (act : G → M.V ≃ₗᵢ[ℂ] M.V)
    (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
    (act_right : ∀ g x b, act g (M.right b x) = M.right (D.alg.action g b) (act g x))
    (act_inner : ∀ g x y, M.inner (act g x) (act g y) = D.alg.action g (M.inner x y))
    (act_cont : ∀ x, Continuous fun g => act g x) (hM : M.CountablyGenerated)
    (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] M.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
    (hc : ∀ f x, ρ f * π x = π x * ρ f) (hQ : ∀ (g : G) x, Q.alg.action g x = x)
    (he : ∀ (g : G) (f : C₀(Y,ℂ)) x S, act g ((ρ f * π x).val (act g⁻¹ S)) =
      (ρ (Analytic.translateZeroAtInfty g f) * π x).val S)
    (hK : ∀ f x, (ρ f * π x).val ∈ M.compactOperators)
    [(Regular.genericModule D M act act_one act_mul act_right act_inner).StronglyContinuous]
    (h₁ : ∀ z, ‖moduleLift M ρ π hc z‖ ≤ ‖z‖)
    (h₂ : ∀ (g : G) z, (Regular.genericModule D M act act_one act_mul act_right act_inner).translate g
      (moduleLift M ρ π hc z) = moduleLift M ρ π hc (((spaceObj ℂ Y).tensor Q).alg.action g z))
    (h₃ : ∀ z, (moduleLift M ρ π hc z).val ∈ M.compactOperators) :
    Regular.genericClass.{u,v} Y Q D M act act_one act_mul act_right act_inner act_cont hM ρ π hc hQ he hK =
      cls (compactCycle (X := (spaceObj ℂ Y).tensor Q) (Y := D)
        (Regular.genericModule D M act act_one act_mul act_right act_inner) hM
        (moduleLift M ρ π hc) h₁ h₂ h₃) := by
  unfold Regular.genericClass Regular.genericCycle compactCycle
  rfl

theorem genericLift_equivariant {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
    (M : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier) (act : G → M.V ≃ₗᵢ[ℂ] M.V)
    (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
    (act_right : ∀ g x b, act g (M.right b x) = M.right (D.alg.action g b) (act g x))
    (act_inner : ∀ g x y, M.inner (act g x) (act g y) = D.alg.action g (M.inner x y))
    (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] M.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
    (hc : ∀ f x, ρ f * π x = π x * ρ f) (hQ : ∀ (g : G) x, Q.alg.action g x = x)
    (he : ∀ (g : G) (f : C₀(Y,ℂ)) x S, act g ((ρ f * π x).val (act g⁻¹ S)) =
      (ρ (Analytic.translateZeroAtInfty g f) * π x).val S)
    [(Regular.genericModule D M act act_one act_mul act_right act_inner).StronglyContinuous] (g : G) (z) :
    (Regular.genericModule D M act act_one act_mul act_right act_inner).translate g (moduleLift M ρ π hc z) =
      moduleLift M ρ π hc (((spaceObj ℂ Y).tensor Q).alg.action g z) :=
  have : (Analytic.zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ)).PreservesStar :=
    Statement.functionAlgebra_preservesStar Y
  Subtype.ext (Regular.moduleLift_equivariant M ρ π hc
    (Analytic.zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ))
    Q.alg.action hQ g ((Regular.genericModule D M act act_one act_mul act_right act_inner).translateMap g)
    (fun f x => ContinuousLinearMap.ext (he g f x)) z)

theorem genericLift_compact {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
    (M : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier)
    (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] M.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
    (hc : ∀ f x, ρ f * π x = π x * ρ f) (hK : ∀ f x, (ρ f * π x).val ∈ M.compactOperators) (z) :
    (moduleLift M ρ π hc z).val ∈ M.compactOperators :=
  have hcl : IsClosed (M.compactOperators : Set (M.V →L[ℂ] M.V)) :=
    Submodule.isClosed_topologicalClosure _
  Regular.moduleLift_compact M ρ π hc M.compactOperators hcl hK z

def genericLinkData {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
    (M : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier) (act : G → M.V ≃ₗᵢ[ℂ] M.V)
    (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
    (act_right : ∀ g x b, act g (M.right b x) = M.right (D.alg.action g b) (act g x))
    (act_inner : ∀ g x y, M.inner (act g x) (act g y) = D.alg.action g (M.inner x y))
    (act_cont : ∀ x, Continuous fun g => act g x) (hM : M.CountablyGenerated)
    (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] M.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
    (hc : ∀ f x, ρ f * π x = π x * ρ f) (hQ : ∀ (g : G) x, Q.alg.action g x = x)
    (he : ∀ (g : G) (f : C₀(Y,ℂ)) x S, act g ((ρ f * π x).val (act g⁻¹ S)) =
      (ρ (Analytic.translateZeroAtInfty g f) * π x).val S)
    (hK : ∀ f x, (ρ f * π x).val ∈ M.compactOperators) : CornerData D :=
  haveI : (Regular.genericModule D M act act_one act_mul act_right act_inner).StronglyContinuous := ⟨act_cont⟩
  linkCorner (X := (spaceObj ℂ Y).tensor Q) (Y := D)
    (Regular.genericModule D M act act_one act_mul act_right act_inner) hM (moduleLift M ρ π hc)
    (fun z => NonUnitalStarAlgHom.norm_apply_le _ z)
    (genericLift_equivariant.{u,v} Y Q D M act act_one act_mul act_right act_inner ρ π hc hQ he)
    (genericLift_compact.{u,v} Y Q D M ρ π hc hK)

def genericLinkPush {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
    (M : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier) (act : G → M.V ≃ₗᵢ[ℂ] M.V)
    (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
    (act_right : ∀ g x b, act g (M.right b x) = M.right (D.alg.action g b) (act g x))
    (act_inner : ∀ g x y, M.inner (act g x) (act g y) = D.alg.action g (M.inner x y))
    (act_cont : ∀ x, Continuous fun g => act g x) (hM : M.CountablyGenerated)
    (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] M.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
    (hc : ∀ f x, ρ f * π x = π x * ρ f) (hQ : ∀ (g : G) x, Q.alg.action g x = x)
    (he : ∀ (g : G) (f : C₀(Y,ℂ)) x S, act g ((ρ f * π x).val (act g⁻¹ S)) =
      (ρ (Analytic.translateZeroAtInfty g f) * π x).val S)
    (hK : ∀ f x, (ρ f * π x).val ∈ M.compactOperators) :
    EquivHom ((spaceObj ℂ Y).tensor Q) (compactObj (genericLinkData.{u,v} Y Q D M act act_one act_mul act_right act_inner act_cont hM ρ π hc hQ he hK).E) :=
  haveI : (Regular.genericModule D M act act_one act_mul act_right act_inner).StronglyContinuous := ⟨act_cont⟩
  linkHom (X := (spaceObj ℂ Y).tensor Q) (Y := D)
    (Regular.genericModule D M act act_one act_mul act_right act_inner) hM (moduleLift M ρ π hc)
    (fun z => NonUnitalStarAlgHom.norm_apply_le _ z)
    (genericLift_equivariant.{u,v} Y Q D M act act_one act_mul act_right act_inner ρ π hc hQ he)
    (genericLift_compact.{u,v} Y Q D M ρ π hc hK)

theorem genericClass_genericLinkData {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    (Y : CocompactSubspace G S) (Q D : Obj.{max u v} ℂ G)
    (M : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier) (act : G → M.V ≃ₗᵢ[ℂ] M.V)
    (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
    (act_right : ∀ g x b, act g (M.right b x) = M.right (D.alg.action g b) (act g x))
    (act_inner : ∀ g x y, M.inner (act g x) (act g y) = D.alg.action g (M.inner x y))
    (act_cont : ∀ x, Continuous fun g => act g x) (hM : M.CountablyGenerated)
    (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] M.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
    (hc : ∀ f x, ρ f * π x = π x * ρ f) (hQ : ∀ (g : G) x, Q.alg.action g x = x)
    (he : ∀ (g : G) (f : C₀(Y,ℂ)) x S, act g ((ρ f * π x).val (act g⁻¹ S)) =
      (ρ (Analytic.translateZeroAtInfty g f) * π x).val S)
    (hK : ∀ f x, (ρ f * π x).val ∈ M.compactOperators) :
    Regular.genericClass.{u,v} Y Q D M act act_one act_mul act_right act_inner act_cont hM ρ π hc hQ he hK ≫ ofHom (genericLinkData.{u,v} Y Q D M act act_one act_mul act_right act_inner act_cont hM ρ π hc hQ he hK).corner =
      ofHom (genericLinkPush.{u,v} Y Q D M act act_one act_mul act_right act_inner act_cont hM ρ π hc hQ he hK) :=
  haveI : (Regular.genericModule D M act act_one act_mul act_right act_inner).StronglyContinuous := ⟨act_cont⟩
  class_corner_of_eq (X := (spaceObj ℂ Y).tensor Q) (Y := D)
    (Regular.genericModule D M act act_one act_mul act_right act_inner) hM (moduleLift M ρ π hc)
    (fun z => NonUnitalStarAlgHom.norm_apply_le _ z)
    (genericLift_equivariant.{u,v} Y Q D M act act_one act_mul act_right act_inner ρ π hc hQ he)
    (genericLift_compact.{u,v} Y Q D M ρ π hc hK)
    _ (genericClass_eq_compactCycle.{u,v} Y Q D M act act_one act_mul act_right act_inner act_cont hM ρ π hc
      hQ he hK (fun z => NonUnitalStarAlgHom.norm_apply_le _ z)
      (genericLift_equivariant.{u,v} Y Q D M act act_one act_mul act_right act_inner ρ π hc hQ he)
      (genericLift_compact.{u,v} Y Q D M ρ π hc hK))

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

local instance linkGenericContinuous : (Regular.genericModule D (Regular.coeffModule μ D) (Regular.act μ D)
    (Regular.actCLM_one μ D) (Regular.actCLM_mul μ D) (Regular.equivariant μ D).act_right
    (Regular.equivariant μ D).act_inner).StronglyContinuous :=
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
  genericLinkData.{u,v} Y (reducedTrivialObj.{max u v,v,v} μ G D) D
    (Regular.coeffModule μ D) (Regular.act μ D) (Regular.actCLM_one μ D) (Regular.actCLM_mul μ D)
    (Regular.equivariant μ D).act_right (Regular.equivariant μ D).act_inner (Regular.continuous_act μ D)
    (Regular.countablyGenerated_coeffModule μ D) (Regular.centralRepresentation μ D θ)
    (Regular.objRepresentation μ D) (Regular.objRepresentation_commute μ D θ)
    (Regular.reducedTrivialObj_action μ D) (Regular.act_central_mul μ D Y θ)
    (Regular.compact_central_mul μ D Y θ)

abbrev linkObj : Obj.{max u v} ℂ G := compactObj (linkData μ D Y θ).E

def linkInclusion : EquivHom D (linkObj μ D Y θ) := (linkData μ D Y θ).corner

def linkPush : EquivHom ((spaceObj ℂ Y).tensor (reducedTrivialObj.{max u v,v,v} μ G D)) (linkObj μ D Y θ) :=
  genericLinkPush.{u,v} Y (reducedTrivialObj.{max u v,v,v} μ G D) D
    (Regular.coeffModule μ D) (Regular.act μ D) (Regular.actCLM_one μ D) (Regular.actCLM_mul μ D)
    (Regular.equivariant μ D).act_right (Regular.equivariant μ D).act_inner (Regular.continuous_act μ D)
    (Regular.countablyGenerated_coeffModule μ D) (Regular.centralRepresentation μ D θ)
    (Regular.objRepresentation μ D) (Regular.objRepresentation_commute μ D θ)
    (Regular.reducedTrivialObj_action μ D) (Regular.act_central_mul μ D Y θ)
    (Regular.compact_central_mul μ D Y θ)

theorem descentKKClass_linkInclusion :
    Regular.descentKKClass.{u,v} μ D Y θ ≫ ofHom (linkInclusion.{u,v} μ D Y θ) =
      ofHom (linkPush.{u,v} μ D Y θ) :=
  genericClass_genericLinkData Y (reducedTrivialObj.{max u v,v,v} μ G D) D
    (Regular.coeffModule μ D) (Regular.act μ D) (Regular.actCLM_one μ D) (Regular.actCLM_mul μ D)
    (Regular.equivariant μ D).act_right (Regular.equivariant μ D).act_inner (Regular.continuous_act μ D)
    (Regular.countablyGenerated_coeffModule μ D) (Regular.centralRepresentation μ D θ)
    (Regular.objRepresentation μ D) (Regular.objRepresentation_commute μ D θ)
    (Regular.reducedTrivialObj_action μ D) (Regular.act_central_mul μ D Y θ)
    (Regular.compact_central_mul μ D Y θ)

end Bost.Criterion.Gamma
