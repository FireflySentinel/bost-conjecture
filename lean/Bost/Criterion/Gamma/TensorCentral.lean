module

public import Bost.Criterion.Gamma.DescentData
public import Bost.KK.ProperSupportedObject
public import Bost.KK.External.TensorObject
public import Bost.KK.External.TensorMultiplier

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma

open Analytic Statement KK KK.External Amenable.HigsonKasparov OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)
  (B : Obj.{u} ℂ G)

local notation "M" => MinimalTensor B.alg.carrier P.obj.alg.carrier
local notation "T" => External.Tensor B.alg.carrier P.obj.alg.carrier

def centerOp (f : C₀(P.space,ℂ)) : M →L[ℂ] M := unitizedRight (Unitization.inr (P.centerHom f))

theorem centerOp_elementary (f : C₀(P.space,ℂ)) (b : B.alg.carrier) (d : P.obj.alg.carrier) :
    centerOp P B f (minimalElementary b d) = minimalElementary b (P.centerHom f * d) := by
  rw [centerOp, unitizedRight_elementary]
  congr 1
  rw [Unitization.fst_inr, Unitization.snd_inr, zero_smul, zero_add]

theorem centerOp_ext {f g : M →L[ℂ] M}
    (h : ∀ b d, f (minimalElementary b d) = g (minimalElementary b d)) : f = g :=
  ContinuousLinearMap.ext_on dense_minimalElementary (by
    rintro _ ⟨⟨b, d⟩, rfl⟩
    exact h b d)

theorem centerOp_add (f g : C₀(P.space,ℂ)) : centerOp P B (f + g) = centerOp P B f + centerOp P B g := by
  refine centerOp_ext P B fun b d => ?_
  rw [_root_.add_apply, centerOp_elementary, centerOp_elementary, centerOp_elementary,
    map_add, add_mul]
  exact Subtype.ext (spatialElementary_add_right _ _ _)

theorem centerOp_smul (c : ℂ) (f : C₀(P.space,ℂ)) : centerOp P B (c • f) = c • centerOp P B f := by
  refine centerOp_ext P B fun b d => ?_
  rw [_root_.smul_apply, centerOp_elementary, centerOp_elementary, map_smul, smul_mul_assoc]
  exact Subtype.ext (spatialElementary_smul_right _ _ _)

theorem centerOp_mul (f g : C₀(P.space,ℂ)) :
    centerOp P B (f * g) = (centerOp P B f).comp (centerOp P B g) := by
  refine centerOp_ext P B fun b d => ?_
  rw [ContinuousLinearMap.comp_apply, centerOp_elementary, centerOp_elementary,
    centerOp_elementary, map_mul, mul_assoc]

theorem elementary_mul (b b' : B.alg.carrier) (d d' : P.obj.alg.carrier) :
    minimalElementary b d * minimalElementary b' d' = minimalElementary (b * b') (d * d') :=
  Subtype.ext (spatialElementary_mul b b' d d').symm

theorem central_commute (f : C₀(P.space,ℂ)) (d d' : P.obj.alg.carrier) :
    P.centerHom f * d * d' = d * (P.centerHom f * d') := by
  rw [(P.central f d).eq, mul_assoc]

theorem centerOp_mul_elementary (f : C₀(P.space,ℂ)) (b : B.alg.carrier) (d : P.obj.alg.carrier) (y : M) :
    centerOp P B f (minimalElementary b d) * y = minimalElementary b d * centerOp P B f y := by
  have h : (ContinuousLinearMap.mul ℂ M (centerOp P B f (minimalElementary b d))) =
      (ContinuousLinearMap.mul ℂ M (minimalElementary b d)).comp (centerOp P B f) := by
    refine centerOp_ext P B fun b' d' => ?_
    change centerOp P B f (minimalElementary b d) * minimalElementary b' d' =
      minimalElementary b d * centerOp P B f (minimalElementary b' d')
    rw [centerOp_elementary, centerOp_elementary, elementary_mul, elementary_mul, central_commute]
  exact DFunLike.congr_fun h y

theorem centerOp_central (f : C₀(P.space,ℂ)) (x y : M) :
    centerOp P B f x * y = x * centerOp P B f y := by
  have h : ((ContinuousLinearMap.mul ℂ M).flip y).comp (centerOp P B f) =
      (ContinuousLinearMap.mul ℂ M).flip (centerOp P B f y) :=
    centerOp_ext P B fun b d => centerOp_mul_elementary P B f b d y
  exact DFunLike.congr_fun h x

theorem centerOp_star (f : C₀(P.space,ℂ)) (x : M) :
    centerOp P B (star f) x = star (centerOp P B f (star x)) := by
  have hc : IsClosed {x : M | centerOp P B (star f) x = star (centerOp P B f (star x))} :=
    isClosed_eq (centerOp P B (star f)).continuous
      (continuous_star.comp ((centerOp P B f).continuous.comp continuous_star))
  have hs : (Submodule.span ℂ (range fun p : B.alg.carrier × P.obj.alg.carrier =>
      minimalElementary p.1 p.2) : Set M) ⊆
      {x : M | centerOp P B (star f) x = star (centerOp P B f (star x))} := by
    intro x hx
    change centerOp P B (star f) x = star (centerOp P B f (star x))
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨b, d⟩, rfl⟩ := hx
      have h₁ : star (minimalElementary b d : M) = minimalElementary (star b) (star d) :=
        Subtype.ext (spatialElementary_star b d).symm
      have h₂ : star (minimalElementary (star b) (P.centerHom f * star d) : M) =
          minimalElementary b (P.centerHom (star f) * d) := by
        refine Subtype.ext ?_
        change star (spatialElementary (star b) (P.centerHom f * star d)) = spatialElementary b _
        rw [← spatialElementary_star, star_star, star_mul, star_star, ← map_star,
          ← (P.central (star f) d).eq]
      rw [h₁, centerOp_elementary, centerOp_elementary, h₂]
    | zero => rw [star_zero, map_zero, map_zero, star_zero]
    | add x y _ _ hx hy => rw [map_add, star_add, map_add, star_add, hx, hy]
    | smul c x _ hx => rw [map_smul, star_smul, map_smul, star_smul, star_star, hx]
  exact closure_minimal hs hc (dense_minimalElementary x)

def tensorDown : T →L[ℂ] M :=
  LinearMap.mkContinuous
    { toFun := shrinkDown
      map_add' := map_add shrinkDown
      map_smul' := map_smul shrinkDown }
    1 fun x => (NonUnitalStarAlgHom.norm_apply_le shrinkDown x).trans (one_mul _).ge

def tensorUp : M →L[ℂ] T :=
  LinearMap.mkContinuous
    { toFun := shrinkUp
      map_add' := map_add shrinkUp
      map_smul' := map_smul shrinkUp }
    1 fun x => (NonUnitalStarAlgHom.norm_apply_le shrinkUp x).trans (one_mul _).ge

theorem tensorDown_up (x : M) : tensorDown P B (tensorUp P B x) = x := by
  change shrinkEquiv (shrinkEquiv.symm x) = x
  exact Equiv.apply_symm_apply _ _

theorem tensorUp_down (x : T) : tensorUp P B (tensorDown P B x) = x := by
  change shrinkEquiv.symm (shrinkEquiv x) = x
  exact Equiv.symm_apply_apply _ _

def tensorCenter (f : C₀(P.space,ℂ)) : T →L[ℂ] T :=
  (tensorUp P B).comp ((centerOp P B f).comp (tensorDown P B))

theorem tensorCenter_up (f : C₀(P.space,ℂ)) (x : M) :
    tensorCenter P B f (tensorUp P B x) = tensorUp P B (centerOp P B f x) := by
  change tensorUp P B (centerOp P B f (tensorDown P B (tensorUp P B x))) = _
  rw [tensorDown_up]

def centralMultiplier (f : C₀(P.space,ℂ)) : 𝓜(ℂ, T) where
  toProd := (tensorCenter P B f, tensorCenter P B f)
  central x y := by
    have h := centerOp_central P B f (shrinkDown x) (shrinkDown y)
    have h' := congrArg (tensorUp P B) h
    change shrinkUp (centerOp P B f (shrinkDown x) * shrinkDown y) =
      shrinkUp (shrinkDown x * centerOp P B f (shrinkDown y)) at h'
    rw [map_mul, map_mul] at h'
    have hx : shrinkUp (shrinkDown x) = x := tensorUp_down P B x
    have hy : shrinkUp (shrinkDown y) = y := tensorUp_down P B y
    rw [hx, hy] at h'
    exact h'

def centralHom : C₀(P.space,ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, T) where
  toFun := centralMultiplier P B
  map_zero' := by
    have h : tensorCenter P B 0 = 0 := by
      have h0 := centerOp_add P B 0 0
      rw [add_zero] at h0
      rw [tensorCenter, left_eq_add.mp h0, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    exact DoubleCentralizer.ext ℂ T _ _ (Prod.ext h h)
  map_add' f g := by
    have h : tensorCenter P B (f + g) = tensorCenter P B f + tensorCenter P B g := by
      rw [tensorCenter, centerOp_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      rfl
    exact DoubleCentralizer.ext ℂ T _ _ (Prod.ext h h)
  map_smul' c f := by
    have h : tensorCenter P B (c • f) = c • tensorCenter P B f := by
      rw [tensorCenter, centerOp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      rfl
    exact DoubleCentralizer.ext ℂ T _ _ (Prod.ext h h)
  map_mul' f g := by
    have hm (f g : C₀(P.space,ℂ)) : tensorCenter P B (f * g) =
        (tensorCenter P B f).comp (tensorCenter P B g) := by
      refine ContinuousLinearMap.ext fun x => ?_
      change _ = tensorCenter P B f (tensorUp P B (centerOp P B g (tensorDown P B x)))
      rw [tensorCenter_up, tensorCenter, centerOp_mul]
      rfl
    have h : tensorCenter P B (f * g) = (tensorCenter P B g).comp (tensorCenter P B f) := by
      rw [mul_comm]
      exact hm g f
    exact DoubleCentralizer.ext ℂ T _ _ (Prod.ext (hm f g) h)
  map_star' f := by
    have h : ∀ x : T, tensorCenter P B (star f) x = star (tensorCenter P B f (star x)) := by
      intro x
      change shrinkUp (centerOp P B (star f) (shrinkDown x)) =
        star (shrinkUp (centerOp P B f (shrinkDown (star x))))
      rw [map_star shrinkDown, centerOp_star, map_star shrinkUp]
    refine DoubleCentralizer.ext ℂ T _ _ (Prod.ext ?_ ?_) <;>
      exact ContinuousLinearMap.ext h

theorem centerOp_minimalAction (g : G) (f f' : C₀(P.space,ℂ)) (hf : ∀ y, f' y = f (g⁻¹ • y)) (x : M) :
    centerOp P B f' (minimalAction B.alg.action P.obj.alg.action g x) =
      minimalAction B.alg.action P.obj.alg.action g (centerOp P B f x) := by
  have hc : IsClosed {x : M | centerOp P B f' (minimalAction B.alg.action P.obj.alg.action g x) =
      minimalAction B.alg.action P.obj.alg.action g (centerOp P B f x)} :=
    isClosed_eq ((centerOp P B f').continuous.comp
        ((minimalAction B.alg.action P.obj.alg.action).isometry g).continuous)
      (((minimalAction B.alg.action P.obj.alg.action).isometry g).continuous.comp
        (centerOp P B f).continuous)
  have hs : (Submodule.span ℂ (range fun p : B.alg.carrier × P.obj.alg.carrier =>
      minimalElementary p.1 p.2) : Set M) ⊆
      {x : M | centerOp P B f' (minimalAction B.alg.action P.obj.alg.action g x) =
        minimalAction B.alg.action P.obj.alg.action g (centerOp P B f x)} := by
    intro x hx
    change centerOp P B f' (minimalAction B.alg.action P.obj.alg.action g x) =
      minimalAction B.alg.action P.obj.alg.action g (centerOp P B f x)
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨b, d⟩, rfl⟩ := hx
      rw [minimalAction_elementary, centerOp_elementary, centerOp_elementary,
        minimalAction_elementary, map_mul, P.equivariant g f f' hf]
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | smul c x _ hx =>
      rw [IsometricAction.map_smul, map_smul, map_smul, IsometricAction.map_smul, hx]
  exact closure_minimal hs hc (dense_minimalElementary x)

def tensorCentralAction : CentralAction (B.tensor P.obj) P.space where
  hom := centralHom P B
  central _ _ := rfl
  equivariant g f f' hf d := by
    change shrinkUp (centerOp P B f' (shrinkDown (shrinkUp
      (minimalAction B.alg.action P.obj.alg.action g (shrinkDown (show T from d)))))) =
      shrinkUp (minimalAction B.alg.action P.obj.alg.action g (shrinkDown (shrinkUp
        (centerOp P B f (shrinkDown (show T from d))))))
    have h (x : M) : shrinkDown (shrinkUp x : T) = x := tensorDown_up P B x
    rw [h, h, centerOp_minimalAction P B g f f' hf]
  nondegenerate := by
    let S : Submodule ℂ T := (Submodule.span ℂ {x : T | ∃ f d, (centralHom P B f).fst d = x}).topologicalClosure
    have hS : IsClosed (S : Set T) := Submodule.isClosed_topologicalClosure _
    have hcd (b : B.alg.carrier) (a : P.obj.alg.carrier) : tensorUp P B (minimalElementary b a) ∈ S := by
      have hcont : Continuous fun a : P.obj.alg.carrier => tensorUp P B (minimalElementary b a) :=
        (tensorUp P B).continuous.comp
          (((spatialBilinear B.alg.carrier P.obj.alg.carrier b).continuous).subtype_mk _)
      have hsub : {a : P.obj.alg.carrier | ∃ f c, P.centerHom f * c = a} ⊆
          (fun a => tensorUp P B (minimalElementary b a)) ⁻¹' (S : Set T) := by
        rintro _ ⟨f, c, rfl⟩
        refine Submodule.le_topologicalClosure _ (Submodule.subset_span
          ⟨f, tensorUp P B (minimalElementary b c), ?_⟩)
        change tensorCenter P B f (tensorUp P B (minimalElementary b c)) = _
        rw [tensorCenter_up, centerOp_elementary]
      exact closure_minimal hsub (hS.preimage hcont) (P.nondegenerate a)
    have hall (x : M) : tensorUp P B x ∈ S := by
      have hs : (Submodule.span ℂ (range fun p : B.alg.carrier × P.obj.alg.carrier =>
          minimalElementary p.1 p.2) : Set M) ⊆ (tensorUp P B) ⁻¹' (S : Set T) := by
        change Submodule.span ℂ _ ≤ S.comap (tensorUp P B : M →ₗ[ℂ] T)
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨⟨b, a⟩, rfl⟩
        exact hcd b a
      exact closure_minimal hs (hS.preimage (tensorUp P B).continuous) (dense_minimalElementary x)
    intro (x : T)
    exact (tensorUp_down P B x) ▸ hall (tensorDown P B x)

end Bost.Criterion.Gamma
