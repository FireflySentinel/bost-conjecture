module

public import Bost.Criterion.GammaLift.Sections
public import Bost.Criterion.Gamma.Sections
public import Bost.Almost.C0TensorIsomorphism
public import Bost.KK.InductionTensorFlip
public import Bost.Criterion.Haar.Objects
public import Bost.KK.External.TensorObject

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement Criterion.Haar Criterion.Gamma
  OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

theorem tensor_clm_ext {A D : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.SeparableSpace D]
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] (f g : External.Tensor A D →L[ℂ] M)
    (h : ∀ a d, f (shrinkUp (minimalElementary a d)) = g (shrinkUp (minimalElementary a d))) :
    f = g := by
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨w, rfl⟩ : ∃ w, shrinkUp w = z := ⟨shrinkDown z, shrinkEquiv.symm_apply_apply z⟩
  have hc : Continuous fun w : MinimalTensor A D => (shrinkUp w : External.Tensor A D) :=
    AddMonoidHomClass.continuous_of_bound (shrinkUp (X := MinimalTensor A D)) 1 fun w => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le _ w
  have he : (fun w : MinimalTensor A D => f (shrinkUp w)) = fun w => g (shrinkUp w) := by
    refine Continuous.ext_on (dense_minimalElementary (A := A) (D := D))
      (f.continuous.comp hc) (g.continuous.comp hc) fun w hw => ?_
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨a, d⟩, rfl⟩ := hw
      exact h a d
    | zero => rw [map_zero, map_zero, map_zero]
    | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
    | smul r a _ ha => rw [map_smul, map_smul, map_smul, ha]
  exact congrFun he w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] (Z : CocompactSubspace G S) (A : Obj.{u} ℂ G)

local notation "Dz" => spaceObj (G := G) ℂ Z

instance functions_separable : TopologicalSpace.SeparableSpace C₀(Z, ℂ) :=
  (spaceObj (G := G) ℂ Z).admissible.2.2

instance carrier_separable : TopologicalSpace.SeparableSpace A.alg.carrier := A.admissible.2.2

def sectionTensor : External.Tensor C₀(Z, ℂ) A.alg.carrier →⋆ₙₐ[ℂ] C₀(Z, A.alg.carrier) :=
  sectionMap (Z := Z) (R := A.alg.carrier)

omit [T2Space G] [SecondCountableTopology G] in
theorem sectionTensor_elementary (f : C₀(Z, ℂ)) (a : A.alg.carrier) (y : Z) :
    sectionTensor Z A (shrinkUp (minimalElementary f a)) y = f y • a := by
  change sectionMap (shrinkUp (minimalElementary f a)) y = f y • a
  rw [sectionMap_elementary]
  rfl

def sectionHom : EquivHom ((Dz).tensor A) (sectionObj (Y := Z) A) where
  toHom := sectionTensor Z A
  equivariant g x := by
    have hc : Continuous (sectionTensor Z A) :=
      AddMonoidHomClass.continuous_of_bound (sectionTensor Z A) 1 fun w => by
        rw [one_mul]
        exact NonUnitalStarAlgHom.norm_apply_le _ w
    let α := External.tensorAction (Dz).alg.action A.alg.action
    let L : External.Tensor C₀(Z, ℂ) A.alg.carrier →L[ℂ] C₀(Z, A.alg.carrier) :=
      ⟨{ toFun := sectionTensor Z A
         map_add' := map_add (sectionTensor Z A)
         map_smul' := map_smul (sectionTensor Z A) }, hc⟩
    let M : External.Tensor C₀(Z, ℂ) A.alg.carrier →L[ℂ] External.Tensor C₀(Z, ℂ) A.alg.carrier :=
      ⟨{ toFun := α g
         map_add' := map_add (α g)
         map_smul' := α.smul_toMonoidHom g }, α.continuous g⟩
    let N : C₀(Z, A.alg.carrier) →L[ℂ] C₀(Z, A.alg.carrier) :=
      ⟨{ toFun := sectionAction (Y := Z) A g
         map_add' := map_add (sectionAction (Y := Z) A g)
         map_smul' := (sectionAction (Y := Z) A).smul_toMonoidHom g },
        (sectionAction (Y := Z) A).continuous g⟩
    have h : L.comp M = N.comp L := by
      refine tensor_clm_ext _ _ fun f a => ?_
      change sectionTensor Z A (α g (shrinkUp (minimalElementary f a))) =
        sectionAction (Y := Z) A g (sectionTensor Z A (shrinkUp (minimalElementary f a)))
      have h1 : α g (shrinkUp (minimalElementary f a)) =
          shrinkUp (minimalElementary ((Dz).alg.action g f) (A.alg.action g a)) := by
        change shrinkEquiv.symm (minimalAction (Dz).alg.action A.alg.action g
          (shrinkEquiv (shrinkEquiv.symm (minimalElementary f a)))) = _
        rw [Equiv.apply_symm_apply]
        rfl
      rw [h1]
      refine ZeroAtInftyContinuousMap.ext fun y => ?_
      exact (sectionTensor_elementary Z A _ _ y).trans
        ((A.alg.action.smul_toMonoidHom g _ a).symm.trans
          (congrArg (A.alg.action g) (sectionTensor_elementary Z A f a (g⁻¹ • y)).symm))
    exact DFunLike.congr_fun h x

omit [T2Space G] [SecondCountableTopology G] in
theorem sectionTensor_bijective : Function.Bijective (sectionTensor Z A) := by
  have h1 : Function.Bijective (sectionInput (Z := Z) (R := A.alg.carrier)) := by
    let p : C₀(Z, ℂ) →⋆ₙₐ[ℂ] C₀(Z, CUnit.{u}) := c0Post scalarLift
    let q : C₀(Z, CUnit.{u}) →⋆ₙₐ[ℂ] C₀(Z, ℂ) := c0Post
      { toFun := ULift.down
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_star' := fun _ => rfl }
    have hpq : p.comp q = NonUnitalStarAlgHom.id ℂ _ :=
      NonUnitalStarAlgHom.ext fun f => ZeroAtInftyContinuousMap.ext fun _ => rfl
    have hqp : q.comp p = NonUnitalStarAlgHom.id ℂ _ :=
      NonUnitalStarAlgHom.ext fun f => ZeroAtInftyContinuousMap.ext fun _ => rfl
    have h2 : Function.Bijective
        (minimalMapBoth p (NonUnitalStarAlgHom.id ℂ A.alg.carrier)) := by
      have key (r : C₀(Z, ℂ) →⋆ₙₐ[ℂ] C₀(Z, CUnit.{u})) (s : C₀(Z, CUnit.{u}) →⋆ₙₐ[ℂ] C₀(Z, ℂ))
          (hrs : r.comp s = NonUnitalStarAlgHom.id ℂ _)
          (w : MinimalTensor C₀(Z, CUnit.{u}) A.alg.carrier) :
          minimalMapBoth r (NonUnitalStarAlgHom.id ℂ A.alg.carrier)
            (minimalMapBoth s (NonUnitalStarAlgHom.id ℂ A.alg.carrier) w) = w := by
        have h := minimalMapBoth_comp s (NonUnitalStarAlgHom.id ℂ A.alg.carrier) r
          (NonUnitalStarAlgHom.id ℂ A.alg.carrier)
        rw [hrs, show (NonUnitalStarAlgHom.id ℂ A.alg.carrier).comp
          (NonUnitalStarAlgHom.id ℂ A.alg.carrier) = NonUnitalStarAlgHom.id ℂ _ from rfl,
          minimalMapBoth_id] at h
        exact (DFunLike.congr_fun h w).symm
      have key' (r : C₀(Z, CUnit.{u}) →⋆ₙₐ[ℂ] C₀(Z, ℂ)) (s : C₀(Z, ℂ) →⋆ₙₐ[ℂ] C₀(Z, CUnit.{u}))
          (hrs : r.comp s = NonUnitalStarAlgHom.id ℂ _)
          (w : MinimalTensor C₀(Z, ℂ) A.alg.carrier) :
          minimalMapBoth r (NonUnitalStarAlgHom.id ℂ A.alg.carrier)
            (minimalMapBoth s (NonUnitalStarAlgHom.id ℂ A.alg.carrier) w) = w := by
        have h := minimalMapBoth_comp s (NonUnitalStarAlgHom.id ℂ A.alg.carrier) r
          (NonUnitalStarAlgHom.id ℂ A.alg.carrier)
        rw [hrs, show (NonUnitalStarAlgHom.id ℂ A.alg.carrier).comp
          (NonUnitalStarAlgHom.id ℂ A.alg.carrier) = NonUnitalStarAlgHom.id ℂ _ from rfl,
          minimalMapBoth_id] at h
        exact (DFunLike.congr_fun h w).symm
      exact ⟨Function.LeftInverse.injective (key' q p hqp),
        Function.RightInverse.surjective (key p q hpq)⟩
    exact h2.comp (shrinkEquiv (X := MinimalTensor C₀(Z, ℂ) A.alg.carrier)).bijective
  have h2 : Function.Bijective (sectionMiddle (Z := Z) (R := A.alg.carrier)) :=
    ⟨ConstantTensor.constantTensorHom_injective, ConstantTensor.constantTensorHom_surjective⟩
  have h3 : Function.Bijective (sectionOutput (Z := Z) (R := A.alg.carrier)) := by
    let p : MinimalTensor CUnit.{u} A.alg.carrier →⋆ₙₐ[ℂ] A.alg.carrier :=
      NonUnitalStarAlgHom.comp (unitTensorInverse A.alg.carrier)
        (shrinkUp (X := MinimalTensor CUnit.{u} A.alg.carrier))
    let q : A.alg.carrier →⋆ₙₐ[ℂ] MinimalTensor CUnit.{u} A.alg.carrier :=
      NonUnitalStarAlgHom.comp (shrinkDown (X := MinimalTensor CUnit.{u} A.alg.carrier))
        (unitTensorHom A.alg.carrier)
    have h1 (a : A.alg.carrier) : p (q a) = a := by
      change (unitEquiv A.alg.carrier).symm (shrinkUp (shrinkDown (unitTensorHom _ a))) = a
      have h : shrinkUp (shrinkDown (unitTensorHom A.alg.carrier a)) =
          unitTensorHom A.alg.carrier a := shrinkEquiv.symm_apply_apply _
      rw [h]
      exact (unitEquiv A.alg.carrier).symm_apply_apply a
    have h2 (w : MinimalTensor CUnit.{u} A.alg.carrier) : q (p w) = w := by
      change shrinkDown (unitTensorHom _ ((unitEquiv A.alg.carrier).symm (shrinkUp w))) = w
      have h : unitTensorHom A.alg.carrier ((unitEquiv A.alg.carrier).symm (shrinkUp w)) =
          shrinkUp w := (unitEquiv A.alg.carrier).apply_symm_apply _
      rw [h]
      exact shrinkEquiv.apply_symm_apply _
    refine Function.bijective_iff_has_inverse.mpr
      ⟨c0Post (Z := Z) q, fun f => ?_, fun f => ?_⟩
    · exact ZeroAtInftyContinuousMap.ext fun y => h2 (f y)
    · exact ZeroAtInftyContinuousMap.ext fun y => h1 (f y)
  exact h3.comp (h2.comp h1)

end Bost.Criterion.GammaLift
