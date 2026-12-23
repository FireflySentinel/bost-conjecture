module

public import Bost.MeyerNest.KKCone
public import Bost.MeyerNest.WeaklyContractible

@[expose] public noncomputable section

namespace Bost.MeyerNest

open CategoryTheory CategoryTheory.Limits KK

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {X Y Z : Obj.{u} 𝕜 G}

def WeakMap (f : X ⟶ Y) : Prop :=
  ∀ (K : Subgroup G) (hK : IsCompact (K : Set G)),
    letI : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
    IsIso ((res K).map f)

theorem WeakMap.restrict {f : X ⟶ Y} (h : WeakMap f) (K : Subgroup G)
    [LocallyCompactSpace K] (hK : IsCompact (K : Set G)) : IsIso ((res K).map f) :=
  h K hK

theorem WeakMap.of_iso (f : X ⟶ Y) [IsIso f] : WeakMap f := by
  intro K hK
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  exact Functor.map_isIso _ _

theorem WeakMap.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : WeakMap f) (hg : WeakMap g) :
    WeakMap (f ≫ g) := by
  intro K hK
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  have := hf.restrict K hK
  have := hg.restrict K hK
  rw [Functor.map_comp]
  infer_instance

theorem WeakMap.cone {f : EquivHom X Y} (hf : WeakMap (ofHom f)) :
    WeaklyContractible (KKCone.obj f) := by
  intro K hK
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  have hr := hf.restrict K hK
  have he : (res K).map (ofHom f) = ofHom (f.pullback K.subtype continuous_subtype_val) :=
    pullback_map_ofHom K.subtype continuous_subtype_val f
  rw [he] at hr
  let f' := f.pullback K.subtype continuous_subtype_val
  have : IsIso (ofHom f') := hr
  have hz := (IsZero.iff_id_eq_zero _).mpr (KKCone.cone_id_zero f')
  exact hz

theorem WeakMap.factor {f : X ⟶ Y} (hf : WeakMap f) (r : SkandalisFactorization f) :
    WeakMap (ofHom r.η) := by
  have : IsIso (ofHom r.θ) := ⟨⟨r.inv, r.hom_inv, r.inv_hom⟩⟩
  rw [← r.fac]
  exact (WeakMap.of_iso _).comp hf

theorem map_weak_of_hom {D : Type*} [Category D] (F : Obj.{u} 𝕜 G ⥤ D)
    (h : ∀ {A B : Obj.{u} 𝕜 G} (g : EquivHom A B), WeakMap (ofHom g) → IsIso (F.map (ofHom g)))
    {f : X ⟶ Y} (hf : WeakMap f) : IsIso (F.map f) := by
  obtain ⟨r⟩ := nonempty_skandalisFactorization f
  have : IsIso (ofHom r.θ) := ⟨⟨r.inv, r.hom_inv, r.inv_hom⟩⟩
  have := h r.η (hf.factor r)
  have : IsIso (F.map (ofHom r.θ) ≫ F.map f) := by rw [← F.map_comp, r.fac]; infer_instance
  exact IsIso.of_isIso_comp_left (F.map (ofHom r.θ)) (F.map f)

end Bost.MeyerNest
