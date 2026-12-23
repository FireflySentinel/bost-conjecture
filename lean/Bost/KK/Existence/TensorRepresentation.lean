module

public import Bost.KK.Existence.TensorGrading
public import Bost.KK.Existence.TensorCreationAdjoint

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle

open Bost.KK.Fiber Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCycle β γ)
  (M : HilbertModule 𝕜 B)


local notation "P" => c.rawTensorPreHilbert M
local notation "H" => c.tensorHilbert M
local notation "N" => c.E.hilbert
local notation "T" => c.generalTensorCreation M

open Bost.KK.Uniqueness

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A} (d : KasparovCycle α β)

local notation "H'" => c.tensorHilbert d.E.hilbert
local notation "T'" => c.generalTensorCreation d.E.hilbert
local notation "E" => c.tensorEquivariant d.E
local notation "amp" => c.tensorAmpHom d.E.hilbert
local notation "Γ" => c.tensorGrading d.E.hilbert d.grading d.grading_star d.grading_square

def tensorRepresentation : A →ₙₐ[𝕜] ((H').V →L[𝕜] (H').V) :=
  let ampHom : d.E.hilbert.adjointable →⋆ₐ[𝕜] (H').adjointable := amp
  { toFun := fun a => (ampHom (repAdj d a)).val
    map_zero' := by
      have h : repAdj d 0 = 0 := Subtype.ext (map_zero d.representation)
      exact congrArg (fun S : (H').adjointable => S.val)
        ((congrArg ampHom h).trans ampHom.map_zero')
    map_add' := fun a b => by
      have h : repAdj d (a + b) = repAdj d a + repAdj d b :=
        Subtype.ext (map_add d.representation a b)
      exact congrArg (fun S : (H').adjointable => S.val)
        ((congrArg ampHom h).trans (ampHom.map_add' (repAdj d a) (repAdj d b)))
    map_mul' := fun a b => by
      have h : repAdj d (a * b) = repAdj d a * repAdj d b :=
        Subtype.ext (map_mul d.representation a b)
      exact congrArg (fun S : (H').adjointable => S.val)
        ((congrArg ampHom h).trans (ampHom.map_mul' (repAdj d a) (repAdj d b)))
    map_smul' := fun r a => by
      have h : repAdj d (r • a) = r • repAdj d a :=
        Subtype.ext (map_smul d.representation r a)
      exact congrArg (fun S : (H').adjointable => S.val)
        ((congrArg ampHom h).trans (ampHom.toAlgHom.toLinearMap.map_smul r (repAdj d a))) }

omit [CStarRing A] in
theorem tensorRepresentation_creation (a : A) (x : d.E.hilbert.V) (y : (N).V) :
    c.tensorRepresentation d a (T' x y)=T' (d.representation a x) y :=
  tensorAmpHom_creation c d.E.hilbert _ x y

omit [CStarRing A] in
theorem tensorRepresentation_star (a : A) : (H').IsAdjoint (c.tensorRepresentation d a) (c.tensorRepresentation d (star a)) := by
  let ampHom : d.E.hilbert.adjointable →⋆ₐ[𝕜] (H').adjointable := amp
  have hs : star (ampHom (repAdj d a)) = ampHom (repAdj d (star a)) :=
    (ampHom.map_star' (repAdj d a)).symm.trans (congrArg ampHom (repAdj_star d a))
  have h := (H').isAdjoint_star (ampHom (repAdj d a))
  rw [hs] at h
  exact h

omit [CStarRing A] in
theorem tensorRepresentation_bound (a : A) : ‖c.tensorRepresentation d a‖≤‖a‖ :=
  (tensorAmp_norm_le c d.E.hilbert (repAdj d a)).trans (d.representation_bound a)

omit [CStarRing A] in
theorem tensorRepresentation_even (a : A) : (Γ).val*c.tensorRepresentation d a=c.tensorRepresentation d a*(Γ).val := by
  apply c.tensor_ext d.E.hilbert
  intro x y
  change (Γ).val (c.tensorRepresentation d a (T' x y)) = c.tensorRepresentation d a ((Γ).val (T' x y))
  rw [tensorRepresentation_creation,tensorGrading_creation,tensorGrading_creation,tensorRepresentation_creation]
  exact congrArg (fun z => T' z (c.grading.val y)) (DFunLike.congr_fun (d.representation_even a) x)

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

omit [CStarRing A] in
theorem tensorGrading_equivariant (g : G) : (E).translate g (Γ)=(Γ) := by
  apply Subtype.ext
  apply c.tensor_ext d.E.hilbert
  intro x y
  change (E).act g ((Γ).val ((E).act g⁻¹ (T' x y))) = (Γ).val (T' x y)
  rw [tensorEquivariant_creation,tensorGrading_creation,tensorEquivariant_creation,tensorGrading_creation]
  exact congrArg₂ (fun a b => T' a b) (DFunLike.congr_fun (congrArg Subtype.val (d.grading_equivariant g)) x)
    (DFunLike.congr_fun (congrArg Subtype.val (c.grading_equivariant g)) y)

theorem tensorAmpRankOne (x z : M.V) :
    (c.tensorAmpHom M (M.adjointableRankOne x z)).val=(T x).comp (c.generalTensorCreationAdjoint M z) := by
  apply c.tensor_ext M
  intro a y
  rw [tensorAmpHom_creation,ContinuousLinearMap.comp_apply,generalTensorCreationAdjoint_creation]
  exact generalTensorCreation_balanced c M _ _ _

end Bost.Analytic.KasparovCycle
