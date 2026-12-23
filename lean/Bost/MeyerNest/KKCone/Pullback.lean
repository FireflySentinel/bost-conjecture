module

public import Bost.MeyerNest.KKCone.Square

@[expose] public section

noncomputable section
open CategoryTheory unitInterval

namespace Bost.MeyerNest.KKCone

open KK Loop

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z W : Obj.{u} 𝕜 G} (f : EquivHom X Y) (b : EquivHom Z Y)


abbrev pb := Factorization.obj f b

abbrev fst := Factorization.pr f b

abbrev snd := Factorization.ev f b

def along (t : I) : EquivHom (pb f b) Y where
  toHom :=
    { toFun := fun p => p.val.2.1 t
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  equivariant _ _ := rfl

theorem along_zero (p : (pb f b).alg.carrier) :
    (along f b 0).toHom p = f.toHom ((fst f b).toHom p) := p.2.1

theorem along_one (p : (pb f b).alg.carrier) :
    (along f b 1).toHom p = b.toHom ((snd f b).toHom p) := p.2.2

theorem along_continuous (p : (pb f b).alg.carrier) :
    Continuous fun t => (along f b t).toHom p := p.val.2.1.continuous

theorem ext_pb {a a' : (pb f b).alg.carrier} (h₁ : (fst f b).toHom a = (fst f b).toHom a')
    (h₂ : (snd f b).toHom a = (snd f b).toHom a')
    (hc : ∀ t, (along f b t).toHom a = (along f b t).toHom a') : a = a' :=
  Subtype.ext (Prod.ext h₁ (Prod.ext (ContinuousMap.ext hc) h₂))

def intoPb (i : EquivHom W X) (j : EquivHom W Z) (H : I → EquivHom W Y)
    (hc : ∀ w, Continuous fun t => (H t).toHom w)
    (h₀ : ∀ w, (H 0).toHom w = f.toHom (i.toHom w))
    (h₁ : ∀ w, (H 1).toHom w = b.toHom (j.toHom w)) : EquivHom W (pb f b) where
  toHom :=
    { toFun := fun w => ⟨(i.toHom w, (pathHom H hc).toHom w, j.toHom w), h₀ w, h₁ w⟩
      map_zero' := Subtype.ext (Prod.ext (map_zero i.toHom)
        (Prod.ext (map_zero (pathHom H hc).toHom) (map_zero j.toHom)))
      map_add' := fun a b => Subtype.ext (Prod.ext (map_add i.toHom a b)
        (Prod.ext (map_add (pathHom H hc).toHom a b) (map_add j.toHom a b)))
      map_mul' := fun a b => Subtype.ext (Prod.ext (map_mul i.toHom a b)
        (Prod.ext (map_mul (pathHom H hc).toHom a b) (map_mul j.toHom a b)))
      map_smul' := fun r a => Subtype.ext (Prod.ext (map_smul i.toHom r a)
        (Prod.ext (map_smul (pathHom H hc).toHom r a) (map_smul j.toHom r a)))
      map_star' := fun a => Subtype.ext (Prod.ext (map_star i.toHom a)
        (Prod.ext (map_star (pathHom H hc).toHom a) (map_star j.toHom a))) }
  equivariant k w := Subtype.ext (Prod.ext (i.equivariant k w)
    (Prod.ext ((pathHom H hc).equivariant k w) (j.equivariant k w)))

theorem continuous_intoPb {T : Type*} [TopologicalSpace T] (p : T → (pb f b).alg.carrier)
    (hi : Continuous fun s => (fst f b).toHom (p s))
    (hj : Continuous fun s => (snd f b).toHom (p s))
    (hc : Continuous fun st : T × I => (along f b st.2).toHom (p st.1)) : Continuous p := by
  let F : C(T × I, Y.alg.carrier) := ⟨_, hc⟩
  exact (hi.prodMk (F.curry.continuous.prodMk hj)).subtype_mk fun s => (p s).property

end Bost.MeyerNest.KKCone
