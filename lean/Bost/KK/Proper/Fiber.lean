module

public import Bost.KK.Proper.SequentialCone
public import Bost.Analytic.Approximation

@[expose] public noncomputable section

namespace Bost.KK.Proper

open Analytic Orbit MeyerNest CategoryTheory CategoryTheory.Limits

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {𝕜 : Type} [RCLike 𝕜] {A B W N : Obj.{u} 𝕜 G}


open KKCone

theorem incl_zero (g : EquivHom A B) (w : B ⟶ A) (hw : w ≫ ofHom g = 𝟙 B) :
    ofHom (incl g) = 0 := by
  have hh := congrArg suspension.map hw
  erw [Functor.map_comp,suspension_map_ofHom,suspension.map_id] at hh
  erw [← Category.id_comp (ofHom (incl g)),← hh,Category.assoc,susp_incl,comp_zero]

theorem res_incl_zero (K : Subgroup G) [LocallyCompactSpace K] (g : EquivHom A B)
    (w : (res K).obj B ⟶ (res K).obj A)
    (hw : w ≫ (res K).map (ofHom g) = 𝟙 _) :
    (res K).map (ofHom (incl g)) = 0 := by
  rw [res_ofHom] at hw ⊢
  exact incl_zero (g.pullback K.subtype continuous_subtype_val) w hw

theorem res_fiber_zero (K : Subgroup G) [LocallyCompactSpace K] (g : EquivHom A B)
    (w : (res K).obj B ⟶ (res K).obj A)
    (hw : w ≫ (res K).map (ofHom g) = 𝟙 _)
    (a : W ⟶ obj g) (ha : (res K).map (a ≫ ofHom (proj g)) = 0) :
    (res K).map a = 0 := by
  rw [Functor.map_comp] at ha
  obtain ⟨b,hb⟩ := res_exact K (proj g) _ ha
  rw [hb,← retract_proj,Functor.map_comp,res_incl_zero K g w hw,comp_zero,comp_zero]

theorem factor_susp (f : EquivHom A B) (β : W ⟶ B.susp)
    (hβ : β ≫ ofHom (incl f) = 0) : ∃ α : W ⟶ A.susp, α ≫ ofHom f.susp = β := by
  obtain ⟨z,hz⟩ := cone_exact (proj (proj f)) (β ≫ ofHom (embed f))
    (by rw [← retract_proj, ← Category.assoc, Category.assoc β, embed_retract, Category.comp_id,hβ])
  refine ⟨-(z ≫ ofHom (KKCone.retract (proj f))), ?_⟩
  have h := congrArg (fun a => a ≫ ofHom (KKCone.retract f)) hz
  change (z ≫ ofHom (proj (proj (proj f)))) ≫ ofHom (KKCone.retract f) =
      (β ≫ ofHom (embed f)) ≫ ofHom (KKCone.retract f) at h
  rw [Category.assoc, ← retract_proj (proj f), Category.assoc, incl_retract,
    Preadditive.comp_neg, Preadditive.comp_neg, Category.assoc, embed_retract,
    Category.comp_id] at h
  change (-(z ≫ ofHom (KKCone.retract (proj f)))) ≫ ofHom f.susp = β
  rw [Preadditive.neg_comp, Category.assoc]
  exact h

end Bost.KK.Proper
