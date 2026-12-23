module

public import Bost.KK.InductionTensorFlipCore
public import Bost.KK.External.TensorZero
public import Bost.MeyerNest.KKCone.Basic
public import Bost.KK.Descent.Factorization.Product

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory CategoryTheory.Limits

namespace Bost.KK.Proper

open Bost.Analytic Bost.KK Bost.KK.External Bost.KK.Factorization

open OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] (X Y D : Obj.{u} ℂ G)

local notation "S" => prodObj X Y
local notation "T" => prodObj (X.tensor D) (Y.tensor D)
local notation "P" => Obj.tensorRightHom D (prodFst X Y)
local notation "Q" => Obj.tensorRightHom D (prodSnd X Y)

def tensorProdHom : EquivHom ((S).tensor D) T := prodLift _ _ P Q

private def productTestType : Bool → Type u
  | false => X.alg.carrier
  | true => Y.alg.carrier

private instance (i : Bool) : NonUnitalCStarAlgebra (productTestType X Y i) := by
  cases i <;> dsimp [productTestType] <;> infer_instance

private def productTest (i : Bool) : (S).alg.carrier →⋆ₙₐ[ℂ] productTestType X Y i :=
  match i with
  | false => (prodFst X Y).toHom
  | true => (prodSnd X Y).toHom

private theorem productTest_norm (a : (S).alg.carrier) (M : ℝ)
    (h : ∀ i, ‖productTest X Y i a‖≤M) : ‖a‖≤M := by
  change max ‖a.1‖ ‖a.2‖ ≤ M
  exact max_le (h false) (h true)

theorem tensorProdHom_injective : Function.Injective (tensorProdHom X Y D).toHom := by
  intro a b h
  apply sub_eq_zero.mp
  apply shrinkEquiv.injective
  refine Eq.trans ?_ (map_zero shrinkDown).symm
  apply minimalMapBoth_jointly_injective_left (productTest X Y) (fun a M _ => productTest_norm X Y a M)
  intro i
  cases i
  · have he : (P).toHom a = (P).toHom b := congrArg Prod.fst h
    have he' : (P).toHom (a-b)=0 := by rw [map_sub,he,sub_self]
    change minimalMapBoth (prodFst X Y).toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier) (shrinkEquiv (a-b))=0
    apply (shrinkEquiv.{u} (X := MinimalTensor X.alg.carrier D.alg.carrier)).symm.injective
    exact he'.trans (map_zero shrinkUp.{u}).symm
  · have he : (Q).toHom a = (Q).toHom b := congrArg Prod.snd h
    have he' : (Q).toHom (a-b)=0 := by rw [map_sub,he,sub_self]
    change minimalMapBoth (prodSnd X Y).toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier) (shrinkEquiv (a-b))=0
    apply (shrinkEquiv.{u} (X := MinimalTensor Y.alg.carrier D.alg.carrier)).symm.injective
    exact he'.trans (map_zero shrinkUp.{u}).symm

private theorem tensorRight_comp {A B C : Obj.{u} ℂ G} (a : EquivHom A B) (b : EquivHom B C) :
    (Obj.tensorRightHom D a).comp (Obj.tensorRightHom D b) = Obj.tensorRightHom D (a.comp b) := by
  apply EquivHom.ext
  intro x
  exact DFunLike.congr_fun (tensorMap_comp a.toHom (NonUnitalStarAlgHom.id ℂ _) b.toHom
    (NonUnitalStarAlgHom.id ℂ _)).symm x

private theorem tensorRight_toHom_zero {A B : Obj.{u} ℂ G} (x : (A.tensor D).alg.carrier) :
    (Obj.tensorRightHom D (EquivHom.zero A B)).toHom x=0 :=
  DFunLike.congr_fun (tensorMap_zero_left (A:=A.alg.carrier) (B:=B.alg.carrier) (D:=D.alg.carrier)) x

private theorem tensorRight_toHom_id (A : Obj.{u} ℂ G) (x : (A.tensor D).alg.carrier) :
    (Obj.tensorRightHom D (EquivHom.id A)).toHom x=x :=
  DFunLike.congr_fun (tensorMap_id (A:=A.alg.carrier) (D:=D.alg.carrier)) x

theorem tensorProdHom_surjective : Function.Surjective (tensorProdHom X Y D).toHom := by
  intro z
  let l := Obj.tensorRightHom D (prodInl X Y)
  let r := Obj.tensorRightHom D (prodInr X Y)
  refine ⟨l.toHom z.1 + r.toHom z.2,?_⟩
  apply Prod.ext
  · change (P).toHom (l.toHom z.1+r.toHom z.2)=z.1
    rw [map_add]
    change (l.comp P).toHom z.1 + (r.comp P).toHom z.2=z.1
    rw [tensorRight_comp,tensorRight_comp]
    have hl : (prodInl X Y).comp (prodFst X Y)=EquivHom.id X := EquivHom.ext (fun _ => rfl)
    have hr : (prodInr X Y).comp (prodFst X Y)=EquivHom.zero Y X := EquivHom.ext (fun _ => rfl)
    rw [hl,hr,tensorRight_toHom_id,tensorRight_toHom_zero,add_zero]
  · change (Q).toHom (l.toHom z.1+r.toHom z.2)=z.2
    rw [map_add]
    change (l.comp Q).toHom z.1 + (r.comp Q).toHom z.2=z.2
    rw [tensorRight_comp,tensorRight_comp]
    have hl : (prodInl X Y).comp (prodSnd X Y)=EquivHom.zero X Y := EquivHom.ext (fun _ => rfl)
    have hr : (prodInr X Y).comp (prodSnd X Y)=EquivHom.id Y := EquivHom.ext (fun _ => rfl)
    rw [hl,hr,tensorRight_toHom_id,tensorRight_toHom_zero,zero_add]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def tensorProdIso : (S).tensor D ≅ T :=
  MeyerNest.KKCone.isoOfBijective (tensorProdHom X Y D)
    ⟨tensorProdHom_injective X Y D,tensorProdHom_surjective X Y D⟩

theorem tensorProd_isZero (hX : IsZero (X.tensor D)) (hY : IsZero (Y.tensor D)) :
    IsZero ((S).tensor D) := by
  apply IsZero.of_iso _ (tensorProdIso X Y D)
  rw [IsZero.iff_id_eq_zero,← prod_sum]
  rw [hX.eq_of_src (ofHom (prodInl (X.tensor D) (Y.tensor D))) 0,
    hY.eq_of_src (ofHom (prodInr (X.tensor D) (Y.tensor D))) 0,comp_zero,comp_zero,add_zero]

end Bost.KK.Proper
