module

public import Bost.MeyerNest.KKCone.Links

@[expose] public noncomputable section
open CategoryTheory unitInterval

namespace Bost.MeyerNest.KKCone

open KK KK.Gluing Loop

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z W : Obj.{u} 𝕜 G} (f : EquivHom X Y) (b : EquivHom Z Y)

theorem pin_start {x : W.Cycle X} {p : W.Cycle Y.path} {u v : W.Cycle Y}
    (hx : star x.operator = x.operator) (hp : star p.operator = p.operator)
    (i : CycleMap f x u) (hi : i.Full)
    (a : CycleMap (Y.ev 0) p u) (c : CycleMap (Y.ev 1) p v)
    (ha : Function.Surjective a.map) (hc : Function.Surjective c.map) :
    ∃ d : W.Cycle (cylinder f), star d.operator = d.operator ∧
      ∃ (l : CycleMap (firstLink f).l d x) (r : CycleMap (snd f (EquivHom.id Y)) d v),
        l.Full ∧ Function.Surjective r.map := by
  obtain ⟨d,hd,l,r,hl,-,h⟩ := glue (firstLink f) i a hx hp ha (surjective_eval Y 0) hi
  let k := (r.comp c).replace (snd f (EquivHom.id Y))
    (fun d => congrArg (fun m => EquivHom.toHom m d) (first_path_end f))
  refine ⟨d,hd,l,k,hl,?_⟩
  intro e
  obtain ⟨w,hw,hw'⟩ := onto_separate c hc.denseRange a zero_ne_one e
  obtain ⟨z,-,hz⟩ := h 0 w ((map_zero i.map).trans hw.symm)
  exact ⟨z,(congrArg c.map hz).trans hw'⟩

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem lift_cycles {x : W.Cycle X} {z : W.Cycle Z}
    (hx : star x.operator = x.operator) (hz : star z.operator = z.operator)
    (h : cls x ≫ ofHom f = cls z ≫ ofHom b) :
    ∃ s : W ⟶ pb f b, s ≫ ofHom (fst f b) = cls x ∧ s ≫ ofHom (snd f b) = cls z := by
  obtain ⟨u,hu,hfu,i,hi⟩ := Gluing.push x hx f
  obtain ⟨v,hv,hbv,j,hj⟩ := Gluing.push z hz b
  obtain ⟨p,hp,a,c,ha,hc⟩ := Joined.of_eq hu hv (hfu.trans (h.trans hbv.symm))
  obtain ⟨d,hd,l,r,hl,hr⟩ := pin_start f hx hp i hi a c ha hc
  obtain ⟨e,he,m,n,hm,hn,-⟩ := glue (secondLink f b) j r hz hd hr (end_surjective f) hj
  refine ⟨cls e,?_,m.class_eq hm he hz⟩
  rw [← second_path_start f b,ofHom_comp,← Category.assoc,n.class_eq hn he hd,l.class_eq hl hd hx]

theorem lift_morphism (a : X ⟶ Z) (h : ofHom f = a ≫ ofHom b) :
    ∃ s : X ⟶ pb f b, s ≫ ofHom (fst f b) = 𝟙 X ∧ s ≫ ofHom (snd f b) = a := by
  let : Fact (Statement.IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
  let : Fact (Statement.IsCStar 𝕜 Z.alg.carrier) := ⟨Z.admissible.2.1⟩
  obtain ⟨z,hz⟩ := cls_surjective a
  obtain ⟨z',he,hz'⟩ := Uniqueness.exists_isSA_rep z
  have he' : cls z' = a := Eq.trans he hz
  have hx : cls (selfHomCycle (EquivHom.id X)) = 𝟙 X :=
    (ofHom_eq_cls_selfHomCycle _).symm.trans (ofHom_id X)
  rw [← he',← hx]
  apply lift_cycles f b (star_zero _) hz'
  rw [hx,Category.id_comp,he',h]

end Bost.MeyerNest.KKCone
