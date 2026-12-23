module

public import Bost.MeyerNest.WeakMap
public import Bost.KK.SuspensionFullyFaithful

@[expose] public noncomputable section

namespace Bost.MeyerNest

open CategoryTheory CategoryTheory.Limits KK

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {X Y W : Obj.{u} 𝕜 G}

def Orthogonal (W : Obj.{u} 𝕜 G) : Prop :=
  ∀ {N : Obj.{u} 𝕜 G}, WeaklyContractible N → ∀ s : W ⟶ N, s = 0

open KKCone

theorem Orthogonal.injective (hW : Orthogonal W) {f : EquivHom X Y}
    (hf : WeakMap (ofHom f)) : Function.Injective (fun α : W ⟶ X => α ≫ ofHom f) := by
  intro α β h
  have he : (α-β) ≫ ofHom f = 0 := by rw [Preadditive.sub_comp, show α ≫ ofHom f = _ from h, sub_self]
  obtain ⟨s,hs⟩ := cone_exact f _ he
  apply sub_eq_zero.mp
  rw [← hs, hW hf.cone s, zero_comp]

theorem Orthogonal.surjective_susp (hW : Orthogonal W) {f : EquivHom X Y}
    (hf : WeakMap (ofHom f)) : Function.Surjective (fun α : W ⟶ X.susp => α ≫ ofHom f.susp) := by
  intro β
  obtain ⟨z,hz⟩ := cone_exact (proj (proj f)) (β ≫ ofHom (embed f))
    (hW hf.cone _)
  refine ⟨-(z ≫ ofHom (retract (proj f))), ?_⟩
  have h := congrArg (fun a => a ≫ ofHom (retract f)) hz
  change (z ≫ ofHom (proj (proj (proj f)))) ≫ ofHom (retract f) =
      (β ≫ ofHom (embed f)) ≫ ofHom (retract f) at h
  rw [Category.assoc, ← retract_proj (proj f), Category.assoc, incl_retract,
    Preadditive.comp_neg, Preadditive.comp_neg, Category.assoc, embed_retract,
    Category.comp_id] at h
  change (-(z ≫ ofHom (retract (proj f)))) ≫ ofHom f.susp = β
  rw [Preadditive.neg_comp, Category.assoc]
  exact h

theorem Orthogonal.bijective_ofHom (hW : Orthogonal W) (hS : Orthogonal W.susp)
    {f : EquivHom X Y} (hf : WeakMap (ofHom f)) :
    Function.Bijective (fun α : W ⟶ X => α ≫ ofHom f) := by
  refine ⟨hW.injective hf, ?_⟩
  intro β
  obtain ⟨γ,hγ⟩ := hS.surjective_susp hf (suspension.map β)
  refine ⟨suspension.preimage (X := W) (Y := X) γ, suspension.map_injective ?_⟩
  erw [Functor.map_comp, suspension.map_preimage (X := W) (Y := X) γ, suspension_map_ofHom]
  exact hγ

theorem Orthogonal.bijective (hW : Orthogonal W) (hS : Orthogonal W.susp)
    {f : X ⟶ Y} (hf : WeakMap f) : Function.Bijective (fun α : W ⟶ X => α ≫ f) := by
  obtain ⟨r⟩ := nonempty_skandalisFactorization f
  have hη := hW.bijective_ofHom hS (hf.factor r)
  have eq : ∀ α : W ⟶ X, (α ≫ r.inv) ≫ ofHom r.η = α ≫ f := by
    intro α
    rw [← r.fac, ← Category.assoc, Category.assoc α, r.inv_hom, Category.comp_id]
  constructor
  · intro α β h
    have h' : α ≫ r.inv = β ≫ r.inv := hη.1 ((eq α).trans (h.trans (eq β).symm))
    simpa only [Category.assoc, r.inv_hom, Category.comp_id] using
      congrArg (fun z => z ≫ ofHom r.θ) h'
  · intro β
    obtain ⟨γ,hγ⟩ := hη.2 β
    exact ⟨γ ≫ ofHom r.θ, by change (γ ≫ ofHom r.θ) ≫ f = β; rw [Category.assoc, r.fac]; exact hγ⟩

end Bost.MeyerNest
