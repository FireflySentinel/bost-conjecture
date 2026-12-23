module

public import Bost.MeyerNest.WeakMap
public import Mathlib.CategoryTheory.Functor.EpiMono

@[expose] public noncomputable section

namespace Bost.MeyerNest.KKCone

open CategoryTheory CategoryTheory.Limits KK

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {X Y W : Obj.{u} 𝕜 G}

variable (K : Subgroup G) [LocallyCompactSpace K]

theorem res_ofHom (f : EquivHom X Y) :
    (res K).map (ofHom f) = ofHom (f.pullback K.subtype continuous_subtype_val) :=
  pullback_map_ofHom K.subtype continuous_subtype_val f

theorem res_exact (f : EquivHom X Y) (a : (res K).obj W ⟶ (res K).obj X)
    (h : a ≫ (res K).map (ofHom f) = 0) :
    ∃ k, a = k ≫ (res K).map (ofHom (proj f)) := by
  rw [res_ofHom] at h
  rw [res_ofHom]
  obtain ⟨k,hk⟩ := cone_exact (f.pullback K.subtype continuous_subtype_val) a h
  exact ⟨k,hk.symm⟩

theorem incl_epi (f : EquivHom X Y) (hm : Mono (ofHom f)) : Epi (ofHom (incl f)) := by
  have hp : ofHom (proj f) = 0 := by
    rw [← cancel_mono (ofHom f), proj_comp, zero_comp]
  obtain ⟨a,ha⟩ := cone_exact (proj f) (𝟙 _) (by rw [Category.id_comp, hp])
  rw [← retract_proj, ← Category.assoc] at ha
  have : IsSplitEpi (ofHom (incl f)) := ⟨⟨⟨_,ha⟩⟩⟩
  infer_instance

theorem res_incl_epi (f : EquivHom X Y) (h : Mono ((res K).map (ofHom f))) :
    Epi ((res K).map (ofHom (incl f))) := by
  rw [res_ofHom] at h ⊢
  exact incl_epi (f.pullback K.subtype continuous_subtype_val) h

theorem res_susp_epi [(S : Obj.{u} 𝕜 K ⥤ _).Faithful]
    (f : EquivHom X Y) (h : Epi ((res K).map (S.map (ofHom f)))) :
    Epi ((res K).map (ofHom f)) := by
  erw [suspension_map_ofHom, res_ofHom] at h
  rw [res_ofHom]
  apply Functor.epi_of_epi_map S
  erw [suspension_map_ofHom]
  exact h

theorem res_epi [(S : Obj.{u} 𝕜 K ⥤ _).Faithful]
    (f : X ⟶ Y) (h : Epi ((res K).map (S.map f))) : Epi ((res K).map f) := by
  obtain ⟨r⟩ := nonempty_skandalisFactorization f
  have : IsIso (ofHom r.θ) := ⟨⟨r.inv,r.hom_inv,r.inv_hom⟩⟩
  have h' : Epi ((res K).map (S.map (ofHom r.η))) := by
    rw [← r.fac, Functor.map_comp, Functor.map_comp]
    infer_instance
  have h'' := res_susp_epi K r.η h'
  rw [← r.fac, Functor.map_comp] at h''
  exact epi_of_epi ((res K).map (ofHom r.θ)) _

theorem relative_kernel (f : X ⟶ Y) : ∃ (B : Obj.{u} 𝕜 G) (j : B ⟶ X),
    j ≫ f = 0 ∧ ∀ (L : Subgroup G) [LocallyCompactSpace L] (a : (res L).obj X ⟶ (res L).obj X),
      a ≫ (res L).map f = 0 → ∃ k, a = k ≫ (res L).map j := by
  obtain ⟨r⟩ := nonempty_skandalisFactorization f
  refine ⟨obj r.η, ofHom (proj r.η) ≫ ofHom r.θ, ?_, ?_⟩
  · rw [Category.assoc, r.fac, proj_comp]
  intro L _ a ha
  have h : (a ≫ (res L).map r.inv) ≫ (res L).map (ofHom r.η) = 0 := by
    rw [Category.assoc, ← Functor.map_comp, ← r.fac, ← Category.assoc, r.inv_hom, Category.id_comp, ha]
  obtain ⟨k,hk⟩ := res_exact L r.η _ h
  refine ⟨k,?_⟩
  rw [Functor.map_comp, ← Category.assoc, ← hk, Category.assoc, ← Functor.map_comp, r.inv_hom,
    (res L).map_id, Category.comp_id]

end Bost.MeyerNest.KKCone
