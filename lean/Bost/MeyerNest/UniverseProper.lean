module

public import Bost.MeyerNest.CoefficientUniverseShapes
public import Bost.KK.ProperSupportedObject
public import Bost.KK.External.TensorObject
public import Bost.LocallyCompact.InvariantMean
public import OAI.Analysis.WeakInfiniteness.ULiftCStar

@[expose] public noncomputable section

open CategoryTheory Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Bost.KK Bost.KK.CoefficientUniverse Bost.KK.External Bost.Analytic OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

namespace ProperSupportedObject

variable (P : ProperSupportedObject.{v,v} G)

local instance : Small.{max u v} P.obj.alg.carrier := smallOfSeparable _

def spaceDown : C₀(ULift.{max u v} P.space,ℂ) →⋆ₙₐ[ℂ] C₀(P.space,ℂ) where
  toFun f := ⟨⟨fun x => f (ULift.up x), f.continuous.comp continuous_uliftUp⟩,
    (zero_at_infty f).comp
      (Homeomorph.ulift.{max u v,v} (X := P.space)).symm.isClosedEmbedding.tendsto_cocompact⟩
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

def spaceUp (f : C₀(P.space,ℂ)) : C₀(ULift.{max u v} P.space,ℂ) :=
  ⟨⟨fun x => f x.down, f.continuous.comp continuous_uliftDown⟩,
    (zero_at_infty f).comp
      (Homeomorph.ulift.{max u v,v} (X := P.space)).isClosedEmbedding.tendsto_cocompact⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem spaceProper : ProperSMul G (ULift.{max u v} P.space) where
  isProperMap_smul_pair := by
    let e : ULift.{max u v} P.space ≃ₜ P.space := Homeomorph.ulift
    have h := (inferInstance : ProperSMul G P.space).isProperMap_smul_pair
    exact ((e.symm.prodCongr e.symm).isProperMap.comp h).comp
      ((Homeomorph.refl G).prodCongr e).isProperMap

def universeLift : ProperSupportedObject.{max u v,v} G :=
  letI : ContinuousSMul G (ULift.{max u v} P.space) :=
    ⟨continuous_uliftUp.comp
      (continuous_fst.smul (continuous_uliftDown.comp continuous_snd))⟩
  letI : ProperSMul G (ULift.{max u v} P.space) := spaceProper.{u,v} P
  letI : T2Space (ULift.{max u v} P.space) :=
    (Homeomorph.ulift.{max u v,v} (X := P.space)).symm.t2Space
  letI : LocallyCompactSpace (ULift.{max u v} P.space) :=
    (Homeomorph.ulift.{max u v,v} (X := P.space)).locallyCompactSpace_iff.mpr inferInstance
  letI : SecondCountableTopology (ULift.{max u v} P.space) :=
    (Homeomorph.ulift.{max u v,v} (X := P.space)).secondCountableTopology
  { obj := CoefficientUniverse.obj.{v,max u v,v} P.obj
    space := ULift.{max u v} P.space
    centerHom := (shrinkUp.{max u v} : P.obj.alg.carrier →⋆ₙₐ[ℂ] _).comp
      (P.centerHom.comp (spaceDown.{u,v} P))
    central := fun f a => by
      have h := (P.central (spaceDown.{u,v} P f) (shrinkDown a)).map
        (shrinkUp.{max u v} : P.obj.alg.carrier →⋆ₙₐ[ℂ] carrier.{v,max u v,v} P.obj)
      rw [up_down P.obj a] at h
      exact h
    nondegenerate := by
      have hs : Function.Surjective
          (shrinkUp.{max u v} : P.obj.alg.carrier →⋆ₙₐ[ℂ] carrier.{v,max u v,v} P.obj) :=
        fun a => ⟨shrinkDown a, up_down P.obj a⟩
      have hc : Continuous
          (shrinkUp.{max u v} : P.obj.alg.carrier →⋆ₙₐ[ℂ] carrier.{v,max u v,v} P.obj) :=
        (coefficientIso.{v,max u v,v} P.obj).toLinearIsometryEquiv.continuous
      refine (hs.denseRange.dense_image hc P.nondegenerate).mono ?_
      rintro _ ⟨_,⟨f,b,rfl⟩,rfl⟩
      exact ⟨spaceUp.{u,v} P f, shrinkUp b, (map_mul shrinkUp (P.centerHom f) b).symm⟩
    equivariant := fun g f f' hf => by
      have h := P.equivariant g (spaceDown.{u,v} P f) (spaceDown.{u,v} P f')
        (fun x => hf (ULift.up x))
      exact (up_action P.obj g (P.centerHom (spaceDown.{u,v} P f))).symm.trans
        (congrArg shrinkUp h) }

private def unitLiftIso :
    CoefficientUniverse.obj.{v,max u v,v} (Obj.unit : Obj.{v} ℂ G) ≅
      (Obj.unit : Obj.{max u v} ℂ G) := by
  let X : Obj.{v} ℂ G := Obj.unit
  let : Small.{max u v} X.alg.carrier := smallOfSeparable _
  let g : (CoefficientUniverse.obj.{v,max u v,v} X).alg.carrier →⋆ₙₐ[ℂ] ULift.{max u v} ℂ :=
    ((uliftStarAlgEquiv.{0,max u v} (A := ℂ)).symm.toStarAlgHom.toNonUnitalStarAlgHom).comp
      (((uliftStarAlgEquiv.{0,v} (A := ℂ)).toStarAlgHom.toNonUnitalStarAlgHom).comp
        (shrinkDown : (CoefficientUniverse.obj.{v,max u v,v} X).alg.carrier →⋆ₙₐ[ℂ] X.alg.carrier))
  let f : EquivHom (CoefficientUniverse.obj.{v,max u v,v} X) (Obj.unit : Obj.{max u v} ℂ G) :=
    ⟨g, fun x a => by
      change ULift.up (shrinkDown (CoefficientUniverse.action X x a)).down =
        ULift.up (shrinkDown a).down
      exact congrArg (fun y : ULift.{v} ℂ => ULift.up.{max u v} y.down)
        (CoefficientUniverse.down_action X x a)⟩
  refine MeyerNest.KKCone.isoOfBijective f ?_
  exact ((uliftStarAlgEquiv.{0,max u v} (A := ℂ)).symm.bijective.comp
    ((uliftStarAlgEquiv.{0,v} (A := ℂ)).bijective.comp (shrinkEquiv (X := X.alg.carrier)).bijective))

theorem universeLift_retract (b : (Obj.unit : Obj.{v} ℂ G) ⟶ P.obj.susp)
    (d : P.obj.susp ⟶ Obj.unit) (h : b ≫ d = 𝟙 Obj.unit) :
    ∃ b' : (Obj.unit : Obj.{max u v} ℂ G) ⟶ (universeLift.{u,v} P).obj.susp,
      ∃ d' : (universeLift.{u,v} P).obj.susp ⟶ Obj.unit, b' ≫ d' = 𝟙 _ := by
  let F := CoefficientUniverse.functor.{v,max u v,v} (G := G)
  let e : F.obj Obj.unit ≅ (Obj.unit : Obj.{max u v} ℂ G) := unitLiftIso.{u,v}
  let s : F.obj P.obj.susp ≅ (F.obj P.obj).susp := CoefficientUniverse.suspIso.{v,max u v,v} P.obj
  refine ⟨e.inv ≫ F.map b ≫ s.hom, s.inv ≫ F.map d ≫ e.hom, ?_⟩
  change (e.inv ≫ F.map b ≫ s.hom) ≫ (s.inv ≫ F.map d ≫ e.hom) = 𝟙 _
  simp only [Category.assoc,s.hom_inv_id_assoc]
  rw [← F.map_comp_assoc,h,F.map_id,Category.id_comp,e.inv_hom_id]

end ProperSupportedObject

theorem exists_universe_retract
    (hHK : ∀ (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H], InvariantRUCMean H →
      ∃ P : ProperSupportedObject.{v,v} H,
        ∃ b : (Obj.unit : Obj.{v} ℂ H) ⟶ P.obj.susp,
          ∃ d : P.obj.susp ⟶ Obj.unit, b ≫ d = 𝟙 _)
    (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] (m : InvariantRUCMean H) :
    ∃ P : ProperSupportedObject.{max u v,v} H,
      ∃ b : (Obj.unit : Obj.{max u v} ℂ H) ⟶ P.obj.susp,
        ∃ d : P.obj.susp ⟶ Obj.unit, b ≫ d = 𝟙 _ := by
  obtain ⟨P,b,d,h⟩ := hHK H m
  exact ⟨ProperSupportedObject.universeLift.{u,v} P,
    ProperSupportedObject.universeLift_retract.{u,v} P b d h⟩

end Bost.Amenable.HigsonKasparov
