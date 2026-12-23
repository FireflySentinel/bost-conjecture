module

public import Bost.KK.InductionTensorFlipCore
public import Bost.KK.External.TensorZero
public import Bost.KK.External.TensorDense
public import Bost.KK.Coproduct.Universal
public import Bost.MeyerNest.KKCone.Basic

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped ENNReal Classical

namespace Bost.KK.Proper

open Bost.Analytic Bost.KK Bost.KK.External Bost.LocallyCompact

open OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G]
    {ι : Type} [Countable ι] (X : ι → Obj.{u} ℂ G) (D : Obj.{u} ℂ G)

local notation "S" => Coproduct.obj X
local notation "Y" => fun i => Obj.tensor (X i) D
local notation "T" => Coproduct.obj Y
local notation "A" => Bost.Statement.GAlgebra.carrier (Obj.alg (Obj.tensor S D))

def tensorSumCoord (i : ι) : EquivHom ((S).tensor D) ((X i).tensor D) :=
  Obj.tensorRightHom D (Coproduct.πHom X i)

def tensorSumRaw : A →⋆ₙₐ[ℂ] lp (fun i => ((X i).tensor D).alg.carrier) ∞ where
  toFun a := ⟨fun i => (tensorSumCoord X D i).toHom a,memℓp_infty ⟨‖a‖,by
    rintro _ ⟨i,rfl⟩
    exact (tensorSumCoord X D i).norm_le a⟩⟩
  map_zero' := lp.ext (funext fun i => map_zero (tensorSumCoord X D i).toHom)
  map_add' a b := lp.ext (funext fun i => map_add (tensorSumCoord X D i).toHom a b)
  map_mul' a b := lp.ext (funext fun i => map_mul (tensorSumCoord X D i).toHom a b)
  map_smul' c a := lp.ext (funext fun i => map_smul (tensorSumCoord X D i).toHom c a)
  map_star' a := lp.ext (funext fun i => map_star (tensorSumCoord X D i).toHom a)

theorem tensorSumRaw_apply (a : A) (i : ι) :
    tensorSumRaw X D a i = (tensorSumCoord X D i).toHom a := rfl

theorem tensorSumRaw_mem (a : A) :
    tensorSumRaw X D a ∈ c0CoefficientSum (𝕜:=ℂ) («A»:=fun i => ((X i).tensor D).alg.carrier) := by
  let V := c0CoefficientSum (𝕜:=ℂ) («A»:=fun i => ((X i).tensor D).alg.carrier)
  let r := (tensorSumRaw X D).comp (shrinkUp (X := MinimalTensor (S).alg.carrier D.alg.carrier))
  let F : MinimalTensor (S).alg.carrier D.alg.carrier →L[ℂ] lp (fun i => ((X i).tensor D).alg.carrier) ∞ :=
    ⟨(r : MinimalTensor (S).alg.carrier D.alg.carrier →ₗ[ℂ]
      lp (fun i => ((X i).tensor D).alg.carrier) ∞), nonUnitalStarHom_continuous r⟩
  have he : F (shrinkDown a) = tensorSumRaw X D a := by
    change tensorSumRaw X D (shrinkUp (shrinkDown a)) = _
    rw [show shrinkUp (shrinkDown a)=a from shrinkEquiv.symm_apply_apply a]
  rw [← he]
  apply ContinuousKasparovCycle.tensorLinear_mem_of_elementary F V.toSubmodule isClosed_c0CoefficientSum
  intro b d
  let E : (S).alg.carrier → A := fun z => shrinkUp (minimalElementary z d)
  have hE : Continuous E := shrinkIsometry.symm.continuous.comp
    (((spatialBilinear (S).alg.carrier D.alg.carrier).flip d).continuous.subtype_mk (fun z => spatialElementary_mem z d))
  have hc : IsClosed {b : (S).alg.carrier | tensorSumRaw X D (E b) ∈ V} :=
    isClosed_c0CoefficientSum.preimage ((nonUnitalStarHom_continuous (tensorSumRaw X D)).comp hE)
  apply closure_minimal (s := ⋃ s, {c : (S).alg.carrier |
      (show ↥(c0CoefficientSum (𝕜:=ℂ) («A»:=fun i => (X i).alg.carrier)) from c) ∈ c0CoefficientStage (𝕜:=ℂ) s})
    (t := {b | tensorSumRaw X D (E b) ∈ V}) ?_ hc (dense_iUnion_c0CoefficientStage b)
  rintro z hz
  obtain ⟨s,hs⟩ := mem_iUnion.mp hz
  change tensorSumRaw X D (E z) ∈ V
  apply subset_closure
  refine ⟨s,fun i hi => ?_⟩
  rw [tensorSumRaw_apply]
  change tensorMap (Coproduct.πHom X i).toHom (NonUnitalStarAlgHom.id ℂ _) (shrinkUp (minimalElementary z d))=0
  rw [tensorMap_elem]
  have hzi : (Coproduct.πHom X i).toHom z=0 := hs i hi
  rw [hzi]
  change shrinkUp (minimalElementary 0 d)=0
  have hz : (minimalElementary («A»:= (X i).alg.carrier) 0 d : MinimalTensor (X i).alg.carrier D.alg.carrier)=0 := by
    apply Subtype.ext
    exact map_zero ((spatialBilinear (X i).alg.carrier D.alg.carrier).flip d)
  rw [hz,map_zero]

def tensorSumHom : EquivHom ((S).tensor D) T where
  toHom :=
    { toFun a := ⟨tensorSumRaw X D a,tensorSumRaw_mem X D a⟩
      map_zero' := Subtype.ext (map_zero (tensorSumRaw X D))
      map_add' a b := Subtype.ext (map_add (tensorSumRaw X D) a b)
      map_mul' a b := Subtype.ext (map_mul (tensorSumRaw X D) a b)
      map_smul' c a := Subtype.ext (map_smul (tensorSumRaw X D) c a)
      map_star' a := Subtype.ext (map_star (tensorSumRaw X D) a) }
  equivariant g a := Subtype.ext (lp.ext (funext fun i => (tensorSumCoord X D i).equivariant g a))

theorem tensorSumHom_eval (a : A) (i : ι) :
    (Coproduct.πHom Y i).toHom ((tensorSumHom X D).toHom a) = (tensorSumCoord X D i).toHom a := rfl

theorem tensorSumHom_injective : Function.Injective (tensorSumHom X D).toHom := by
  intro a b h
  apply sub_eq_zero.mp
  apply shrinkEquiv.injective
  refine Eq.trans ?_ (map_zero shrinkDown).symm
  apply minimalMapBoth_jointly_injective_left (fun i => (Coproduct.πHom X i).toHom)
    (fun z C hC h => show ‖z‖≤C from lp.norm_le_of_forall_le hC h)
  intro i
  have hh := congrArg (Coproduct.πHom Y i).toHom h
  rw [tensorSumHom_eval,tensorSumHom_eval] at hh
  have hz : (tensorSumCoord X D i).toHom (a-b)=0 := by rw [map_sub,hh,sub_self]
  change minimalMapBoth (Coproduct.πHom X i).toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier) (shrinkEquiv (a-b))=0
  apply (shrinkEquiv.{u} (X := MinimalTensor (X i).alg.carrier D.alg.carrier)).symm.injective
  exact hz.trans (map_zero shrinkUp.{u}).symm

theorem tensorSum_insertion (i : ι) (b : ((X i).tensor D).alg.carrier) :
    (tensorSumHom X D).toHom ((Obj.tensorRightHom D (Coproduct.ιHom X i)).toHom b) =
      (Coproduct.ιHom Y i).toHom b := by
  classical
  apply Subtype.ext
  apply lp.ext
  funext j
  change ((tensorMap (Coproduct.πHom X j).toHom (NonUnitalStarAlgHom.id ℂ _)).comp
    (tensorMap (Coproduct.ιHom X i).toHom (NonUnitalStarAlgHom.id ℂ _))) b = (lp.single (E:=fun k => ((X k).tensor D).alg.carrier) ∞ i b) j
  rw [← tensorMap_comp]
  by_cases hj : j=i
  · subst j
    have he : (Coproduct.πHom X i).toHom.comp (Coproduct.ιHom X i).toHom = NonUnitalStarAlgHom.id ℂ _ := by
      ext a
      exact c0CoefficientEval_insert (𝕜:=ℂ) («A»:=fun k => (X k).alg.carrier) i a
    rw [he,show (NonUnitalStarAlgHom.id ℂ D.alg.carrier).comp (NonUnitalStarAlgHom.id ℂ _) =
      NonUnitalStarAlgHom.id ℂ _ from rfl,tensorMap_id,lp.single_apply_self]
    rfl
  · have he : (Coproduct.πHom X j).toHom.comp (Coproduct.ιHom X i).toHom = 0 := by
      ext a
      exact c0CoefficientEval_insert_of_ne (𝕜:=ℂ) («A»:=fun k => (X k).alg.carrier) hj a
    rw [he,show (NonUnitalStarAlgHom.id ℂ D.alg.carrier).comp (NonUnitalStarAlgHom.id ℂ _) =
      NonUnitalStarAlgHom.id ℂ _ from rfl,tensorMap_zero_left,lp.single_apply_ne _ _ _ hj]
    rfl

theorem tensorSumHom_surjective : Function.Surjective (tensorSumHom X D).toHom := by
  have hc := nonUnitalStarHom_isClosed_range (tensorSumHom X D).toHom
  intro b
  apply closure_minimal (s := ⋃ s, {c : (T).alg.carrier |
      (show ↥(c0CoefficientSum (𝕜:=ℂ) («A»:=fun i => (Obj.tensor (X i) D).alg.carrier)) from c) ∈ c0CoefficientStage (𝕜:=ℂ) s})
    (t := range (tensorSumHom X D).toHom) ?_ hc (dense_iUnion_c0CoefficientStage b)
  intro c hc'
  obtain ⟨s,hs⟩ := mem_iUnion.mp hc'
  refine ⟨∑ i∈s,(Obj.tensorRightHom D (Coproduct.ιHom X i)).toHom (c.val i),?_⟩
  rw [map_sum]
  conv_rhs => rw [c0CoefficientStage_eq_sum c hs]
  exact Finset.sum_congr rfl fun i _ => tensorSum_insertion X D i (c.val i)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def tensorSumIso : (S).tensor D ≅ T :=
  MeyerNest.KKCone.isoOfBijective (tensorSumHom X D)
    ⟨tensorSumHom_injective X D,tensorSumHom_surjective X D⟩

theorem tensorSum_isZero (h : ∀ i, IsZero ((X i).tensor D)) : IsZero ((S).tensor D) := by
  apply IsZero.of_iso _ (tensorSumIso X D)
  rw [IsZero.iff_id_eq_zero]
  apply Coproduct.hom_ext
  intro i
  exact (h i).eq_of_src _ _

end Bost.KK.Proper
