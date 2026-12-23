module

public import Bost.MeyerNest.KKCone.Paths

@[expose] public noncomputable section

open unitInterval

namespace Bost.KK.Excision

open MeyerNest.KKCone

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

structure SemiSplit {J A Q : Obj.{u} ℂ G} (i : EquivHom J A) (p : EquivHom A Q) where
  lift : Q.alg.carrier →L[ℂ] A.alg.carrier
  injective : Function.Injective i.toHom
  exact : ∀ x, p.toHom x = 0 ↔ ∃ a, i.toHom a = x
  proj_lift : ∀ y, p.toHom (lift y) = y
  norm_lift : ∀ y, ‖lift y‖ ≤ ‖y‖
  lift_action : ∀ g y, lift (Q.alg.action g y) = A.alg.action g (lift y)
  positive : ∀ (n : ℕ) (y : Fin n → Q.alg.carrier) (x : Fin n → A.alg.carrier),
    ∃ z, ∑ a, ∑ b, star (x a) * lift (star (y a) * y b) * x b = star z * z

namespace SemiSplit

variable {J A Q : Obj.{u} ℂ G} {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

include E in
theorem proj_incl (a : J.alg.carrier) : p.toHom (i.toHom a) = 0 :=
  (E.exact _).mpr ⟨a, rfl⟩

def coneInclusion : EquivHom J (obj p) :=
  intoCone p i (fun _ => EquivHom.zero J Q) (fun _ => continuous_const) (fun _ => rfl)
    (fun a => (E.proj_incl a).symm)

theorem coneInclusion_proj : E.coneInclusion.comp (MeyerNest.KKCone.proj p) = i :=
  EquivHom.ext fun _ => rfl

theorem eval_coneInclusion (t : I) (a : J.alg.carrier) :
    (eval p t).toHom (E.coneInclusion.toHom a) = 0 := rfl

end SemiSplit

end Bost.KK.Excision
