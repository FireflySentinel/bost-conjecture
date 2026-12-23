module

public import Bost.KK.Orbit.MackeyWeak
public import Bost.KK.Orbit.OpenSubgroupCone
public import Bost.MeyerNest.Detection
public import Bost.KK.SuspensionFullyFaithful

@[expose] public noncomputable section

open Set Topology CategoryTheory CategoryTheory.Limits

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact MeyerNest KKCone

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem isIso_of_cone_zero {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y)
    (h : IsZero (KKCone.obj f)) : IsIso (ofHom f) := by
  let β : Y.susp ⟶ Y.susp := 𝟙 Y.susp
  have hz : (β ≫ ofHom (KKCone.embed f)) ≫ ofHom (proj (proj f)) = 0 := h.eq_of_tgt _ _
  obtain ⟨z,hz'⟩ := cone_exact (proj (proj f)) (β ≫ ofHom (KKCone.embed f)) hz
  let γ := -(z ≫ ofHom (retract (proj f)))
  have hγ : γ ≫ ofHom f.susp = β := by
    have h₁ := congrArg (fun a => a ≫ ofHom (retract f)) hz'
    change (z ≫ ofHom (proj (proj (proj f)))) ≫ ofHom (retract f) =
        (β ≫ ofHom (KKCone.embed f)) ≫ ofHom (retract f) at h₁
    rw [Category.assoc, ← retract_proj (proj f), Category.assoc, incl_retract,
      Preadditive.comp_neg, Preadditive.comp_neg, Category.assoc, embed_retract,
      Category.comp_id] at h₁
    change (-(z ≫ ofHom (retract (proj f)))) ≫ ofHom f.susp = β
    rw [Preadditive.neg_comp, Category.assoc]
    exact h₁
  let α : Y ⟶ X := suspension.preimage γ
  have hα : α ≫ ofHom f = 𝟙 Y := by
    apply suspension.map_injective
    erw [Functor.map_comp,suspension.map_preimage,suspension_map_ofHom]
    exact hγ.trans (suspension.map_id Y).symm
  have hβ : ofHom f ≫ α = 𝟙 X := by
    have hs : (ofHom f ≫ α - 𝟙 X) ≫ ofHom f = 0 := by
      rw [Preadditive.sub_comp,Category.assoc,hα,Category.comp_id,Category.id_comp,sub_self]
    obtain ⟨b,hb⟩ := cone_exact f _ hs
    have hb₀ : b = 0 := h.eq_of_tgt _ _
    rw [hb₀,zero_comp] at hb
    exact sub_eq_zero.mp hb.symm
  exact ⟨⟨α,hβ,hα⟩⟩

theorem weakMap_of_cone {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y)
    (h : WeaklyContractible (KKCone.obj f)) : WeakMap (ofHom f) := by
  intro K hK
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  have hz := h.isZero K hK
  let f' := f.pullback K.subtype continuous_subtype_val
  have h' : IsZero (KKCone.obj f') := hz
  have he : (res K).map (ofHom f) = ofHom f' :=
    pullback_map_ofHom K.subtype continuous_subtype_val f
  rw [he]
  exact isIso_of_cone_zero f' h'

variable (U : OpenSubgroup G)

theorem indFunctor_weakMap {X Y : Obj.{u} 𝕜 U} (f : X ⟶ Y) (h : WeakMap f) :
    WeakMap ((indFunctor U).map f) := by
  obtain ⟨r⟩ := nonempty_skandalisFactorization f
  have hη := h.factor r
  have hc := weaklyContractible_indObj U (KKCone.obj r.η) hη.cone
  have hd : WeaklyContractible (KKCone.obj (indHom U r.η)) := by
    intro K hK
    let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
    exact (hc.isZero K hK).of_iso ((res K).mapIso (indConeIso U r.η)).symm
  have hmap : WeakMap ((indFunctor U).map (ofHom r.η)) := by
    change WeakMap (indKKMap U (ofHom r.η))
    rw [indKKMap_ofHom]
    exact weakMap_of_cone _ hd
  have hi : IsIso r.inv := ⟨⟨ofHom r.θ,r.inv_hom,r.hom_inv⟩⟩
  have he : f = r.inv ≫ ofHom r.η := by
    rw [← r.fac,← Category.assoc,r.inv_hom,Category.id_comp]
  rw [he,Functor.map_comp]
  exact (WeakMap.of_iso ((indFunctor U).map r.inv)).comp hmap

end Bost.KK.Orbit
