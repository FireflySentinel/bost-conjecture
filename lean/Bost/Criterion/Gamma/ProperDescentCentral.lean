module

public import Bost.Criterion.Gamma.TensorCentral

@[expose] public noncomputable section

open TopologicalSpace
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma

open Analytic Statement KK KK.External Amenable.HigsonKasparov OAI.WeakPureInfiniteness

universe u v

theorem intertwine_of_dense {M₁ T₁ M₂ T₂ : Type*} [NormedAddCommGroup M₁] [NormedSpace ℂ M₁]
    [NormedAddCommGroup T₁] [NormedSpace ℂ T₁] [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
    [NormedAddCommGroup T₂] [NormedSpace ℂ T₂] (F : T₁ →L[ℂ] T₂) (up₁ : M₁ →L[ℂ] T₁)
    (down₁ : T₁ →L[ℂ] M₁) (c₁ : M₁ →L[ℂ] M₁) (up₂ : M₂ →L[ℂ] T₂) (down₂ : T₂ →L[ℂ] M₂)
    (c₂ : M₂ →L[ℂ] M₂) (h₁ : ∀ x, up₁ (down₁ x) = x) {s : Set M₁}
    (hs : Dense (Submodule.span ℂ s : Set M₁))
    (h : ∀ x ∈ s, F (up₁ (c₁ x)) = up₂ (c₂ (down₂ (F (up₁ x))))) (d : T₁) :
    F (up₁ (c₁ (down₁ d))) = up₂ (c₂ (down₂ (F d))) := by
  have he : F.comp (up₁.comp c₁) = up₂.comp (c₂.comp (down₂.comp (F.comp up₁))) :=
    ContinuousLinearMap.ext_on hs h
  have h' : F (up₁ (c₁ (down₁ d))) = up₂ (c₂ (down₂ (F (up₁ (down₁ d))))) :=
    DFunLike.congr_fun he (down₁ d)
  rw [h₁] at h'
  exact h'

def starHomCLM {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) : A →L[ℂ] B :=
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun x y => map_add f x y
      map_smul' := fun c x => map_smul f c x }
    1 fun x => (NonUnitalStarAlgHom.norm_apply_le f x).trans (one_mul _).ge

theorem tensorCentralAction_tensorRightHom {G : Type v} [Group G] [TopologicalSpace G]
    (P : ProperSupportedObject.{u,v} G) {B C : Obj.{u} ℂ G} (f : EquivHom B C)
    (g : C₀(P.space,ℂ)) (d : (B.tensor P.obj).alg.carrier) :
    (Obj.tensorRightHom P.obj f).toHom (((tensorCentralAction P B).hom g).fst d) =
      ((tensorCentralAction P C).hom g).fst ((Obj.tensorRightHom P.obj f).toHom d) := by
  have hF (b : B.alg.carrier) (a : P.obj.alg.carrier) :
      starHomCLM (Obj.tensorRightHom P.obj f).toHom (tensorUp P B (minimalElementary b a)) =
        tensorUp P C (minimalElementary (f.toHom b) a) :=
    External.tensorMap_elem f.toHom (NonUnitalStarAlgHom.id ℂ P.obj.alg.carrier) b a
  refine intertwine_of_dense (starHomCLM (Obj.tensorRightHom P.obj f).toHom) (tensorUp P B)
    (tensorDown P B) (centerOp P B g) (tensorUp P C) (tensorDown P C) (centerOp P C g)
    (tensorUp_down P B) dense_minimalElementary ?_ d
  rintro _ ⟨⟨b, a⟩, rfl⟩
  change starHomCLM (Obj.tensorRightHom P.obj f).toHom
      (tensorUp P B (centerOp P B g (minimalElementary b a))) =
    tensorUp P C (centerOp P C g (tensorDown P C
      (starHomCLM (Obj.tensorRightHom P.obj f).toHom (tensorUp P B (minimalElementary b a)))))
  rw [centerOp_elementary, hF, hF, tensorDown_up, centerOp_elementary]

end Bost.Criterion.Gamma
