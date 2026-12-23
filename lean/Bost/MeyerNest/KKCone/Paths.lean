module

public import Bost.MeyerNest.KKCone.Basic
public import Bost.MeyerNest.Reversal

@[expose] public section

noncomputable section
open CategoryTheory unitInterval

namespace Bost.MeyerNest.KKCone

open KK Statement Loop

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    {X Y Z : Obj.{u} 𝕜 G} (f : EquivHom X Y)


def eval (t : I) : EquivHom (obj f) Y where
  toHom :=
    { toFun := fun p => p.val.2 t
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  equivariant _ _ := rfl

@[simp] theorem eval_zero (p : (obj f).alg.carrier) : (eval f 0).toHom p = 0 := p.2.1

@[simp] theorem eval_one (p : (obj f).alg.carrier) :
    (eval f 1).toHom p = f.toHom ((proj f).toHom p) := p.2.2

theorem eval_continuous (p : (obj f).alg.carrier) :
    Continuous fun t => (eval f t).toHom p := p.val.2.continuous

theorem ext_obj {a b : (obj f).alg.carrier} (hp : (proj f).toHom a = (proj f).toHom b)
    (he : ∀ t, (eval f t).toHom a = (eval f t).toHom b) : a = b :=
  Subtype.ext (Prod.ext hp (ContinuousMap.ext he))

theorem eval_incl (a : Y.susp.alg.carrier) (t : I) :
    (eval f t).toHom ((incl f).toHom a) = (atTime Y t).toHom a :=
  (atTime_apply Y t a).symm

theorem proj_incl (a : Y.susp.alg.carrier) : (proj f).toHom ((incl f).toHom a) = 0 := rfl

def intoCone (g : EquivHom Z X) (P : I → EquivHom Z Y)
    (h : ∀ b, Continuous fun t => (P t).toHom b)
    (h₀ : ∀ b, (P 0).toHom b = 0) (h₁ : ∀ b, (P 1).toHom b = f.toHom (g.toHom b)) :
    EquivHom Z (obj f) where
  toHom :=
    { toFun := fun b => ⟨(g.toHom b, (pathHom P h).toHom b), h₀ b, h₁ b⟩
      map_zero' := Subtype.ext (Prod.ext (map_zero g.toHom) (map_zero (pathHom P h).toHom))
      map_add' := fun a b => Subtype.ext (Prod.ext (map_add g.toHom a b)
        (map_add (pathHom P h).toHom a b))
      map_mul' := fun a b => Subtype.ext (Prod.ext (map_mul g.toHom a b)
        (map_mul (pathHom P h).toHom a b))
      map_smul' := fun r b => Subtype.ext (Prod.ext (map_smul g.toHom r b)
        (map_smul (pathHom P h).toHom r b))
      map_star' := fun b => Subtype.ext (Prod.ext (map_star g.toHom b)
        (map_star (pathHom P h).toHom b)) }
  equivariant k b := Subtype.ext (Prod.ext (g.equivariant k b) ((pathHom P h).equivariant k b))

theorem continuous_intoCone {T : Type*} [TopologicalSpace T] (p : T → (obj f).alg.carrier)
    (hp : Continuous fun s => (proj f).toHom (p s))
    (he : Continuous fun st : T × I => (eval f st.2).toHom (p st.1)) : Continuous p := by
  let F : C(T × I, Y.alg.carrier) := ⟨_, he⟩
  exact (hp.prodMk F.curry.continuous).subtype_mk fun s => (p s).property

end Bost.MeyerNest.KKCone
