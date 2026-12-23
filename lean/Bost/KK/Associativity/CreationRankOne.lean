module

public import Bost.KK.Associativity.CarrierEquiv
public import Bost.KK.Associativity.CreationCorner
public import Bost.KK.Associativity.MixedSquareCompact
public import Bost.KK.Existence.TensorRepresentation

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Uniqueness Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G A B C : Type*} [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {d : KasparovCycle α β} {c : KasparovCycle β γ} {e : KasparovCycle α γ}
  {Y : d.E.hilbert.V →L[𝕜] c.E.hilbert.V →L[𝕜] e.E.hilbert.V}
  (hI : ∀ x x' y y', e.E.hilbert.inner (Y x y) (Y x' y')=
    c.E.hilbert.inner y (c.representation (d.E.hilbert.inner x x') y'))
  (hD : Dense (Submodule.span 𝕜 (Set.range fun p : d.E.hilbert.V × c.E.hilbert.V => Y p.1 p.2) : Set e.E.hilbert.V))

local notation "M₀" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "H" => c.tensorHilbert (M₀)
local notation "W" => e.E.hilbert
local notation "X" => c.generalTensorCreation (M₀)


local notation "U" => carrierEquivOfInner hI hD


def creationAdjointOfInner (x : (M₀).V) : (W).V →L[𝕜] (N).V :=
  (c.generalTensorCreationAdjoint (M₀) x).comp (U).symm.toLinearIsometry.toContinuousLinearMap

omit [CStarRing A] [StarModule 𝕜 A] in
theorem creationAdjointOfInner_creation (x y : (M₀).V) (η : (N).V) :
    creationAdjointOfInner hI hD x (Y y η)=c.representation ((M₀).inner x y) η := by
  change c.generalTensorCreationAdjoint (M₀) x ((U).symm (Y y η))=_
  rw [← carrierEquivOfInner_apply hI hD y η,(U).symm_apply_apply,c.generalTensorCreationAdjoint_creation]

omit [CStarRing A] [StarModule 𝕜 A] in
theorem creationAdjointOfInner_isAdjoint (x : (M₀).V) (η : (N).V) (z : (W).V) :
    (W).inner (Y x η) z=(N).inner η (creationAdjointOfInner hI hD x z) := by
  change (W).inner (Y x η) z=(N).inner η (c.generalTensorCreationAdjoint (M₀) x ((U).symm z))
  rw [← carrierEquivOfInner_apply hI hD x η,← (U).apply_symm_apply z,carrierEquivOfInner_inner,(U).symm_apply_apply]
  exact c.generalTensorCreation_isAdjoint (M₀) x η ((U).symm z)

include hI hD in
omit [CStarRing A] [StarModule 𝕜 A] in
theorem creation_balanced_ofInner (a : B) (x : (M₀).V) (η : (N).V) :
    Y ((M₀).right a x) η=Y x (c.representation a η) := by
  rw [← carrierEquivOfInner_apply hI hD,← carrierEquivOfInner_apply hI hD,c.generalTensorCreation_balanced]

omit [CStarRing A] [StarModule 𝕜 A] in
theorem ampHom_rankOne_creation (x y : (M₀).V) :
    (ampHom hI hD ((M₀).adjointableRankOne x y)).val=(Y x).comp (creationAdjointOfInner hI hD y) := by
  apply amp_ext hD
  intro z η
  rw [ampHom_apply]
  change Y ((M₀).right ((M₀).inner y z) x) η=Y x (creationAdjointOfInner hI hD y (Y z η))
  rw [creationAdjointOfInner_creation,creation_balanced_ofInner hI hD]

end Bost.KK.Associativity
