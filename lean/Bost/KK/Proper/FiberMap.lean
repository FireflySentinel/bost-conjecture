module

public import Bost.KK.Proper.Fiber

@[expose] public noncomputable section

namespace Bost.KK.Proper

open Analytic Orbit MeyerNest CategoryTheory CategoryTheory.Limits

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {𝕜 : Type} [RCLike 𝕜] {A B W N : Obj.{u} 𝕜 G}

open KKCone

variable {f : A ⟶ W} {g : B ⟶ W}
    (F : SkandalisFactorization f) (J : SkandalisFactorization g) (t : A ⟶ B)

theorem fiber_map (ht : t ≫ g = f) :
    ∃ a : obj F.η ⟶ obj J.η,
      ofHom (incl F.η) ≫ a = ofHom (incl J.η) ∧
      a ≫ ofHom (proj J.η) = ofHom (proj F.η) ≫ ofHom F.θ ≫ t ≫ J.inv := by
  have h : ofHom F.η ≫ 𝟙 W = (ofHom F.θ ≫ t ≫ J.inv) ≫ ofHom J.η := by
    rw [Category.comp_id,Category.assoc,Category.assoc,← J.fac,← Category.assoc J.inv,
      J.inv_hom,Category.id_comp,ht,F.fac]
  obtain ⟨a,ha,hb⟩ := complete_tri F.η J.η _ _ h
  erw [S.map_id, Category.id_comp] at ha
  exact ⟨a,ha,hb.symm⟩

theorem fiber_zero (K : Subgroup G) [LocallyCompactSpace K]
    (σ : (res K).obj W ⟶ (res K).obj B)
    (hσ : σ ≫ (res K).map g = 𝟙 _) (ht : (res K).map t = (res K).map f ≫ σ)
    (a : obj F.η ⟶ obj J.η)
    (ha : a ≫ ofHom (proj J.η) = ofHom (proj F.η) ≫ ofHom F.θ ≫ t ≫ J.inv) :
    (res K).map a = 0 := by
  refine res_fiber_zero K J.η (σ ≫ (res K).map J.inv) ?_ a ?_
  · rw [Category.assoc,← Functor.map_comp,← J.fac,← Category.assoc,J.inv_hom,
      Category.id_comp,hσ]
  · rw [ha,Functor.map_comp,Functor.map_comp,Functor.map_comp,ht,
      Category.assoc ((res K).map f),← Category.assoc ((res K).map (ofHom F.θ))]
    rw [← Functor.map_comp,F.fac,← Category.assoc,← Functor.map_comp,proj_comp,
      Functor.map_zero,zero_comp]

end Bost.KK.Proper
