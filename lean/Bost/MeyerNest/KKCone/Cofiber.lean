module

public import Bost.MeyerNest.KKCone.Restriction

@[expose] public noncomputable section

namespace Bost.MeyerNest.KKCone

open CategoryTheory CategoryTheory.Limits KK

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {X Y W : Obj.{u} 𝕜 G}

theorem factor_incl (f : EquivHom X Y) (h : Y ⟶ W) (hh : ofHom f ≫ h = 0) :
    ∃ b : obj f ⟶ S.obj W, ofHom (incl f) ≫ b = S.map h := by
  let g := zeroHom W
  have hz : ofHom f ≫ h = (0 : X ⟶ zeroObj) ≫ ofHom g := by rw [hh,zero_comp]
  obtain ⟨b,hb,-⟩ := complete_tri f g 0 h hz
  let e := isoOfBijective (incl g) (incl_bijective_zero W)
  refine ⟨b ≫ e.inv, ?_⟩
  erw [← Category.assoc,hb]
  change (S.map h ≫ e.hom) ≫ e.inv = S.map h
  erw [Category.assoc, e.hom_inv_id, Category.comp_id]

variable [(S : Obj.{u} 𝕜 G ⥤ _).Full] [(S : Obj.{u} 𝕜 G ⥤ _).Faithful]

theorem cofiber_lift {B : Obj.{u} 𝕜 G} (f : EquivHom X Y)
    (e : S.obj B ≅ obj f) (v : Y ⟶ B) (hv : S.map v = ofHom (incl f) ≫ e.inv)
    (h : Y ⟶ W) (hh : ofHom f ≫ h = 0) : ∃ d, h = v ≫ d := by
  obtain ⟨b,hb⟩ := factor_incl f h hh
  let d : B ⟶ W := S.preimage (e.hom ≫ b)
  refine ⟨d,S.map_injective ?_⟩
  erw [Functor.map_comp, hv, show S.map d = e.hom ≫ b from S.map_preimage _, Category.assoc,
    e.inv_hom_id_assoc, hb]

omit [(S : Obj.{u} 𝕜 G ⥤ _).Full] [(S : Obj.{u} 𝕜 G ⥤ _).Faithful] in
theorem cofiber_epi {B : Obj.{u} 𝕜 G} (f : EquivHom X Y)
    (e : S.obj B ≅ obj f) (v : Y ⟶ B) (hv : S.map v = ofHom (incl f) ≫ e.inv)
    (K : Subgroup G) [LocallyCompactSpace K] [(S : Obj.{u} 𝕜 K ⥤ _).Faithful]
    (h : Mono ((res K).map (ofHom f))) : Epi ((res K).map v) := by
  apply res_epi K
  erw [hv,Functor.map_comp]
  have := res_incl_epi K f h
  exact epi_comp ((res K).map (ofHom (incl f))) ((res K).map e.inv)

theorem relative_cofiber (q : X ⟶ Y) (r : SkandalisFactorization q)
    (B : Obj.{u} 𝕜 G) (e : S.obj B ≅ obj r.η) :
    ∃ v : Y ⟶ B, q ≫ v = 0 ∧ (∀ {A : Obj.{u} 𝕜 G} (h : Y ⟶ A), q ≫ h = 0 → ∃ d, h = v ≫ d) ∧
      ∀ (K : Subgroup G) [LocallyCompactSpace K] [(S : Obj.{u} 𝕜 K ⥤ _).Faithful],
        Mono ((res K).map q) → Epi ((res K).map v) := by
  have : IsIso (ofHom r.θ) := ⟨⟨r.inv,r.hom_inv,r.inv_hom⟩⟩
  let v : Y ⟶ B := S.preimage (ofHom (incl r.η) ≫ e.inv)
  have hv : S.map v = ofHom (incl r.η) ≫ e.inv := S.map_preimage _
  refine ⟨v, ?_, ?_, ?_⟩
  · apply (cancel_epi (ofHom r.θ)).1
    rw [← Category.assoc, r.fac, comp_zero]
    apply S.map_injective
    erw [Functor.map_comp, suspension_map_ofHom, hv, ← Category.assoc, susp_incl, zero_comp, S.map_zero]
  · intro A h hh
    apply cofiber_lift r.η e v hv h
    rw [← r.fac, Category.assoc, hh, comp_zero]
  · intro K _ _ hm
    apply cofiber_epi r.η e v hv K
    rw [← r.fac, Functor.map_comp]
    infer_instance

end Bost.MeyerNest.KKCone
