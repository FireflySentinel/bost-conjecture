module

public import Bost.KK.Graded.TensorAmpHom
public import Bost.KK.Graded.TensorCreationAdjoint

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCorrespondence

open Bost.KK.Fiber Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCorrespondence β γ)
  (M : HilbertModule 𝕜 B)


local notation "P" => c.rawTensorPreHilbert M
local notation "H" => c.tensorHilbert M
local notation "N" => c.E.hilbert
local notation "T" => c.generalTensorCreation M

open Bost.KK.Uniqueness

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A} (d : KasparovCorrespondence α β)

local notation "H'" => c.tensorHilbert d.E.hilbert
local notation "T'" => c.generalTensorCreation d.E.hilbert
local notation "E" => c.tensorEquivariant d.E
local notation "amp" => c.tensorAmpHom d.E.hilbert

local instance gradedRepSourceAlgebra : Algebra 𝕜 d.E.hilbert.adjointable :=
  d.E.hilbert.adjointable.algebra
local instance gradedRepSourceModule : Module 𝕜 d.E.hilbert.adjointable :=
  Algebra.toModule
local instance gradedRepTargetAlgebra : Algebra 𝕜 (H').adjointable :=
  (H').adjointable.algebra
local instance gradedRepTargetModule : Module 𝕜 (H').adjointable :=
  Algebra.toModule

def ampRep {A₀ R₀ L₀ Z₀ : Type*}
    [NonUnitalRing A₀] [Module 𝕜 A₀]
    [Ring R₀] [Algebra 𝕜 R₀] [Star R₀] [Ring L₀] [Algebra 𝕜 L₀] [Star L₀]
    [Ring Z₀] [Algebra 𝕜 Z₀]
    (a : R₀ →⋆ₐ[𝕜] L₀) (b : A₀ →ₙₐ[𝕜] R₀) (i : L₀ →ₐ[𝕜] Z₀) :
    A₀ →ₙₐ[𝕜] Z₀ :=
  i.toNonUnitalAlgHom.comp (a.toAlgHom.toNonUnitalAlgHom.comp b)

def tensorRepresentation : A →ₙₐ[𝕜] ((H').V →L[𝕜] (H').V) :=
  ampRep (amp) (correspondenceAdjRep d) (H').adjointable.val

omit [CStarRing A] in
theorem tensorRepresentation_creation (a : A) (x : d.E.hilbert.V) (y : (N).V) :
    c.tensorRepresentation d a (T' x y)=T' (d.representation a x) y :=
  tensorAmpHom_creation c d.E.hilbert _ x y

omit [CStarRing A] in
theorem tensorRepresentation_star (a : A) : (H').IsAdjoint (c.tensorRepresentation d a) (c.tensorRepresentation d (star a)) := by
  have h := (H').isAdjoint_star ((amp) (repAdj d a))
  rw [← map_star,repAdj_star] at h
  exact h

omit [CStarRing A] in
theorem tensorRepresentation_bound (a : A) : ‖c.tensorRepresentation d a‖≤‖a‖ :=
  (KasparovCorrespondence.tensorAmp_norm_le c d.E.hilbert (repAdj d a)).trans (d.representation_bound a)

omit [CStarRing A] in
theorem tensorAmp_translate (g : G) (S : d.E.hilbert.adjointable) :
    (E).translate g ((amp) S)=(amp) (d.E.translate g S) := by
  apply Subtype.ext
  apply c.tensor_ext d.E.hilbert
  intro x y
  change (E).act g (((amp) S).val ((E).act g⁻¹ (T' x y))) = ((amp) (d.E.translate g S)).val (T' x y)
  rw [tensorEquivariant_creation,tensorAmpHom_creation,tensorEquivariant_creation,tensorAmpHom_creation,
    c.E.act_inv]
  rfl

omit [CStarRing A] in
theorem tensorRepresentation_equivariant (g : G) (a : A) :
    (E).translateMap g (c.tensorRepresentation d a)=c.tensorRepresentation d (α g a) := by
  have h : d.E.translate g (repAdj d a)=repAdj d (α g a) := Subtype.ext (d.representation_equivariant g a)
  exact congrArg Subtype.val ((c.tensorAmp_translate d g (repAdj d a)).trans (congrArg (amp) h))

theorem tensorAmpRankOne (x z : M.V) :
    (c.tensorAmpHom M (M.adjointableRankOne x z)).val=(T x).comp (c.generalTensorCreationAdjoint M z) := by
  apply c.tensor_ext M
  intro a y
  rw [tensorAmpHom_creation,ContinuousLinearMap.comp_apply,generalTensorCreationAdjoint_creation]
  exact generalTensorCreation_balanced c M _ _ _

end Bost.Analytic.KasparovCorrespondence
