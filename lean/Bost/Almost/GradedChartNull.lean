module

public import Bost.Almost.GradedChartTransport
public import Bost.Almost.GradedTensorNull
public import Bost.Almost.GradedCliffordPullback

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External Bost.KK.External.GradedExterior
open Bost.LocallyCompact Bost.Lafforgue Bost.Lafforgue.Dirac OAI.WeakPureInfiniteness
open MeasureTheory MeasureTheory.Measure CategoryTheory.Limits TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.LocallyCompact

local instance pulledTransportPreserves {G Q A : Type*} [Group G] [TopologicalSpace G] [Group Q]
    [TopologicalSpace Q] [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ Q A) [α.PreservesStar]
    (φ : G →* Q) : (α.pullbackGroup φ).PreservesStar :=
  ⟨fun g a => IsometricAction.PreservesStar.map_star (α := α) (φ g) a⟩

def GradedIdentityNull {G : Type} {A : Type 1} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} (κ : CoefficientGrading α) : Prop :=
  ∃ c d : GradedKasparovCycle.{1,0,1,1} κ κ,
    Nonempty (GradedHomomorphismIdentity κ c) ∧ Subsingleton d.E.hilbert.V ∧ GradedClassRel c d

theorem gradedIdentityNull_transport {G : Type} {A C : Type 1} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C]
    {α : IsometricAction ℂ G A} {γ : IsometricAction ℂ G C}
    {κA : CoefficientGrading α} {κC : CoefficientGrading γ} (E : IsometricStarAlgebraEquiv ℂ A C)
    (he : ∀ g a, E.toLinearIsometryEquiv (α g a) = γ g (E.toLinearIsometryEquiv a))
    (hg : ∀ a, E.toLinearIsometryEquiv (κA.grade a) = κC.grade (E.toLinearIsometryEquiv a))
    (h : GradedIdentityNull κA) : GradedIdentityNull κC := by
  obtain ⟨c,d,hc,hd,hr⟩ := h
  exact ⟨c.coefficientTransport E E he he hg hg,d.coefficientTransport E E he he hg hg,
    ⟨GradedHomomorphismIdentity.coefficientTransport E he hg c hc.some⟩,hd,
    GradedClassRel.coefficientTransport E E he he hg hg hr⟩

theorem pulledSectionIdentity_null
    {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q X] [ContinuousSMul Q X]
    {B : Type} [NonUnitalCStarAlgebra B] [SeparableSpace B] (T : SectionTransport Q X B)
    [T.action.PreservesStar]
    (θ : B →⋆ₙₐ[ℂ] B) (hθ : Function.Involutive θ)
    (hComm₀ : ∀ g x b, θ (T.transport g x b) = T.transport g x (θ b))
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    [MulAction H X] [ContinuousSMul H X] (φ : H →* Q) (hφ : Continuous φ)
    (hact : ∀ (g : H) (x : X), g • x = φ g • x)
    {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ H N) [ν.PreservesStar] [ν.StronglyContinuous]
    (K : Subgroup H) [(ν.pullbackGroup K.subtype).PreservesStar]
    [(ν.pullbackGroup K.subtype).StronglyContinuous]
    (q : (H ⧸ K) ≃ₜ X) (hq : ∀ (g : H) (x : H ⧸ K), q (g • x) = g • q x)
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsHaarMeasure μ]
    (hK : IsClosed (K : Set H)) (P : InducedCutoffPartition K μ hK)
    (h : IsZero (actionObject (ν.pullbackGroup K.subtype))) :
    GradedIdentityNull (leftCoefficientGrading ν
      (κ := (transportCoefficientGrading T θ hθ hComm₀).pullbackAs φ
        (T.action.pullbackGroup φ) fun _ _ => rfl)) := by
  have hComm : ∀ (g : H) (x : X) (b : B),
      θ ((sectionTransportAlong T φ hφ hact).transport g x b) =
        (sectionTransportAlong T φ hφ hact).transport g x (θ b) :=
    fun g x b => hComm₀ (φ g) x b
  have : (sectionTransportAlong T φ hφ hact).action.PreservesStar :=
    (sectionTransportAlong T φ hφ hact).preservesStar
  have hhom (g : H) : actionHom (sectionTransportAlong T φ hφ hact).action g =
      actionHom (T.action.pullbackGroup φ) g := by
    apply NonUnitalStarAlgHom.ext
    intro b
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change T.transport (φ g) x (b (g⁻¹ • x)) = T.transport (φ g) x (b ((φ g)⁻¹ • x))
    rw [hact,map_inv]
  obtain ⟨c,d,hc,hd,hr⟩ := Bost.Almost.constantGradedIdentity_null
    (sectionTransportAlong T φ hφ hact) ν θ hθ hComm K q hq μ hK P h
  let E : IsometricStarAlgebraEquiv ℂ (MinimalTensor C₀(X,B) N) (MinimalTensor C₀(X,B) N) :=
    { toLinearIsometryEquiv := LinearIsometryEquiv.refl ℂ _
      map_mul := fun _ _ => rfl
      map_star := fun _ => rfl }
  have he : ∀ (g : H) (b : MinimalTensor C₀(X,B) N),
      E.toLinearIsometryEquiv (minimalAction (sectionTransportAlong T φ hφ hact).action ν g b) =
      minimalAction (T.action.pullbackGroup φ) ν g (E.toLinearIsometryEquiv b) := by
    intro g b
    change minimalMapBoth (actionHom (sectionTransportAlong T φ hφ hact).action g) (actionHom ν g) b =
      minimalMapBoth (actionHom (T.action.pullbackGroup φ) g) (actionHom ν g) b
    rw [hhom]
  have hg : ∀ b : MinimalTensor C₀(X,B) N,
      E.toLinearIsometryEquiv
        ((leftCoefficientGrading ν (κ := transportCoefficientGrading
          (sectionTransportAlong T φ hφ hact) θ hθ hComm)).grade b) =
      (leftCoefficientGrading ν (κ := (transportCoefficientGrading T θ hθ hComm₀).pullbackAs φ
        (T.action.pullbackGroup φ) fun _ _ => rfl)).grade (E.toLinearIsometryEquiv b) :=
    fun _ => rfl
  exact gradedIdentityNull_transport E he hg ⟨c,d,hc,hd,hr⟩

end Bost.LocallyCompact

namespace Bost.LieQuotient.SymmetricModel

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] (M : SymmetricModel H)

local notation "V" => M.rangeSymGroup.V
local notation "C" => M.chart
local notation "φ" => M.toChartGroup
local notation "hφ" => M.continuous_toChartGroup
local notation "CF" => CliffordFibre V

local instance : CStarAlgebra CF := cliffordFibreCStar V

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

attribute [local instance] chartPullbackAction chartPullbackContinuous

local instance : ((C).cliffordAction.pullbackGroup (φ)).PreservesStar :=
  ⟨fun g _ => IsometricAction.PreservesStar.map_star (α := (C).cliffordAction) ((φ) g) _⟩

variable {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ H N) [ν.PreservesStar] [ν.StronglyContinuous]

local notation "K" => leftCoefficientGrading ν (κ := Bost.Lafforgue.Chart.cliffordPullbackGrading (C) (φ))

local instance chartStabilizerStar : (ν.pullbackGroup M.Ktilde.subtype).PreservesStar :=
  ⟨fun k a => IsometricAction.PreservesStar.map_star (α := ν) (k:H) a⟩
local instance chartStabilizerContinuous : (ν.pullbackGroup M.Ktilde.subtype).StronglyContinuous :=
  IsometricAction.StronglyContinuous.pullbackGroup inferInstance M.Ktilde.subtype continuous_subtype_val

local instance : LocallyCompactSpace M.Ktilde := M.isClosed_Ktilde.locallyCompactSpace

theorem chartCliffordIdentity_null
    (h : IsZero (actionObject (ν.pullbackGroup M.Ktilde.subtype))) :
    GradedIdentityNull (K) := by
  let : MeasurableSpace M.Ktilde := borel _
  let : BorelSpace M.Ktilde := ⟨rfl⟩
  let μ := haarMeasure (Classical.choice (PositiveCompacts.nonempty' (α := M.Ktilde)))
  let P := inducedCutoffPartition M.Ktilde μ M.isClosed_Ktilde
  exact pulledSectionIdentity_null (C).cliffordSectionTransport
    (cliffordGrade V).toNonUnitalStarAlgHom cliffordGrade_square
    (fun g x b => (C).cliffordTransport_grade g x b) (φ) (hφ) (fun _ _ => rfl) ν M.Ktilde
    M.chartCliffordCoset M.chartCliffordCoset_equivariant μ M.isClosed_Ktilde P h

end Bost.LieQuotient.SymmetricModel
