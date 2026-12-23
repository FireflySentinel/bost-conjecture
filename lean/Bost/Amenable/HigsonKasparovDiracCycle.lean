module

public import Bost.Amenable.HigsonKasparovProperNorm
public import Bost.Amenable.HigsonKasparovModification
public import Bost.Amenable.HigsonKasparovFrameChoice
public import Bost.Amenable.Asymptotic.Cycle
public import Bost.KK.External.SmallModule
public import Bost.KK.External.TensorBase

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK Bost.KK.External

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (d : Frame P) (hF : ∀ a, Continuous fun g => F.map g a)
  [E.StronglyContinuous] [SeparableSpace E.hilbert.V] (τ : ExtensionLift P E)
  (hL : ∀ (g : G) (a : P.obj.alg.carrier), F.map g a - τ.lift a ∈ compactPart E)

local notation "A" => P.obj.alg.carrier

local instance diracOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance diracStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [LocallyCompactSpace G] in
include hF in
theorem small_essential : Small.{u} (essentialEquivariant F hD d).hilbert.V := by
  have : SeparableSpace (essentialEquivariant F hD d).hilbert.V :=
    separable_essential F hD d hF
  exact smallOfSeparable _

def diracTarget : HilbertObj D :=
  letI := small_essential F hD d hF
  letI : SeparableSpace (essentialEquivariant F hD d).hilbert.V :=
    separable_essential F hD d hF
  { module := shrinkEquivariant (essentialEquivariant F hD d)
    continuous := ⟨fun x =>
      (moduleIso (essentialEquivariant F hD d).hilbert).symm.continuous.comp
        (continuous_translation F hD d hF
          ((moduleIso (essentialEquivariant F hD d).hilbert) x))⟩
    separable := (moduleIso (essentialEquivariant F hD d).hilbert).symm.surjective.denseRange
      |>.separableSpace (moduleIso (essentialEquivariant F hD d).hilbert).symm.continuous }

def diracShrink :
    (essentialEquivariant F hD d).hilbert.adjointable →⋆ₐ[ℂ]
      (diracTarget F hD d hF).module.hilbert.adjointable :=
  letI := small_essential F hD d hF
  shrinkAdjointable (essentialEquivariant F hD d).hilbert

omit [LocallyCompactSpace G] in
theorem diracShrink_translate (g : G)
    (T : (essentialEquivariant F hD d).hilbert.adjointable) :
    (diracTarget F hD d hF).module.translate g (diracShrink F hD d hF T) =
      diracShrink F hD d hF ((essentialEquivariant F hD d).translate g T) := by
  let := small_essential F hD d hF
  exact shrink_translate (essentialEquivariant F hD d) g T

omit [LocallyCompactSpace G] in
theorem diracShrink_compact (T : (essentialEquivariant F hD d).hilbert.adjointable)
    (hT : T.val ∈ (essentialEquivariant F hD d).hilbert.compactOperators) :
    (diracShrink F hD d hF T).val ∈
      (diracTarget F hD d hF).module.hilbert.compactOperators := by
  let := small_essential F hD d hF
  exact shrinkAdjointable_compact (essentialEquivariant F hD d).hilbert T hT

omit [LocallyCompactSpace G] in
theorem continuous_diracShrink : Continuous (diracShrink F hD d hF) :=
  AddMonoidHomClass.continuous_of_bound (diracShrink F hD d hF) 1 fun T => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le (diracShrink F hD d hF).toNonUnitalStarAlgHom T

def diracRepresentation : A →⋆ₙₐ[ℂ] (diracTarget F hD d hF).module.hilbert.adjointable :=
  (diracShrink F hD d hF).toNonUnitalStarAlgHom.comp
    (show A →⋆ₙₐ[ℂ] (essentialEquivariant F hD d).hilbert.adjointable from repE F hD)

def diracOperator : (diracTarget F hD d hF).module.hilbert.adjointable :=
  diracShrink F hD d hF (properM F hD d 1)

omit [LocallyCompactSpace G] in
theorem diracRepresentation_apply (a : A) :
    diracRepresentation F hD d hF a = diracShrink F hD d hF (repM F hD d a) := rfl

omit [LocallyCompactSpace G] in
theorem diracOperator_selfAdjoint : star (diracOperator F hD d hF) = diracOperator F hD d hF := by
  have h : star (properM F hD d 1) = properM F hD d 1 := properAdjointable_star F hD d 1
  change star (diracShrink F hD d hF (properM F hD d 1)) = _
  rw [← map_star, h]
  rfl

def diracCycle : OddCycle P.obj D where
  target := diracTarget F hD d hF
  representation := diracRepresentation F hD d hF
  representation_equivariant g a := by
    rw [diracRepresentation_apply, diracShrink_translate, diracRepresentation_apply]
    exact congrArg _ (translate_repE F hD d g a)
  operator := diracOperator F hD d hF
  compact_adjoint a := by
    rw [diracOperator_selfAdjoint, sub_self, mul_zero]
    exact (diracTarget F hD d hF).module.hilbert.compactOperators.zero_mem
  compact_square a := by
    have h : diracRepresentation F hD d hF a *
          (diracOperator F hD d hF * diracOperator F hD d hF - diracOperator F hD d hF) =
        diracShrink F hD d hF (repM F hD d a *
          (properM F hD d 1 * properM F hD d 1 - properM F hD d 1)) := by
      rw [map_mul, map_sub, map_mul]
      rfl
    rw [h]
    exact diracShrink_compact F hD d hF _ (square_proper_compact F hD d τ hL a)
  compact_translate g a := by
    have h : diracRepresentation F hD d hF a *
          ((diracTarget F hD d hF).module.translate g (diracOperator F hD d hF) -
            diracOperator F hD d hF) =
        diracShrink F hD d hF (repM F hD d a * (properM F hD d g - properM F hD d 1)) := by
      rw [map_mul, map_sub, diracOperator, diracShrink_translate]
      exact congrArg (fun T => diracShrink F hD d hF (repM F hD d a) *
          (diracShrink F hD d hF T - diracShrink F hD d hF (properM F hD d 1)))
        (translate_properAdjointable F hD d g)
    rw [h]
    exact diracShrink_compact F hD d hF _ (translate_proper_compact F hD d τ hL g a)
  compact_commutator a := by
    have h : diracRepresentation F hD d hF a * diracOperator F hD d hF -
          diracOperator F hD d hF * diracRepresentation F hD d hF a =
        diracShrink F hD d hF (repM F hD d a * properM F hD d 1 -
          properM F hD d 1 * repM F hD d a) := by
      rw [map_sub, map_mul, map_mul]
      rfl
    rw [h]
    exact diracShrink_compact F hD d hF _ (commutator_proper_compact F hD d τ hL a)
  continuous_translate a := by
    have h (g : G) : diracRepresentation F hD d hF a *
          ((diracTarget F hD d hF).module.translate g (diracOperator F hD d hF) -
            diracOperator F hD d hF) =
        diracShrink F hD d hF (repM F hD d a * (properM F hD d g - properM F hD d 1)) := by
      rw [map_mul, map_sub, diracOperator, diracShrink_translate]
      exact congrArg (fun T => diracShrink F hD d hF (repM F hD d a) *
          (diracShrink F hD d hF T - diracShrink F hD d hF (properM F hD d 1)))
        (translate_properAdjointable F hD d g)
    exact ((continuous_diracShrink F hD d hF).comp
      (continuous_translate_defect F hD d hF τ hL a)).congr fun g => (h g).symm

theorem exists_diracCycle (P : ProperSupportedObject.{u,v} G) (D : Bost.KK.Obj.{u} ℂ G)
    (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b) (H : HilbertObj D)
    (τ : ExtensionLift P H.module) : Nonempty (OddCycle P.obj D) := by
  have : SeparableSpace P.obj.alg.carrier := P.obj.admissible.2.2
  obtain ⟨F, hF, hL⟩ := exists_crossedLift τ hD
  obtain ⟨v, hsa, hn, ht⟩ := exists_frame P.obj.alg.carrier
  exact ⟨diracCycle F hD ⟨v, hsa, hn, ht⟩ hF τ hL⟩

end Bost.Amenable.HigsonKasparov.ProperExtension
