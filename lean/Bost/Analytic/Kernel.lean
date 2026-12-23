module

public import Definitions.Analytic.Kernel

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Tactic.Abel

@[expose] public section

namespace Bost.Analytic

section Kernel

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (p : A →+ B) (q : C →+ D) (f : A →+ C) (g : B →+ D)
    (h : q.comp f = g.comp p)

@[simp] theorem kernelMap_val (x : p.ker) : (kernelMap p q f g h x).val = f x.val := rfl

theorem kernelMap_surjective (hf : Function.Surjective f) (hg : Function.Injective g) :
    Function.Surjective (kernelMap p q f g h) := by
  intro y
  obtain ⟨x, hx⟩ := hf y.val
  have hpx : p x = 0 := hg (by
    have hqy : q y.val = 0 := y.property
    have hs : q (f x) = g (p x) := DFunLike.congr_fun h x
    rw [← hs, hx, hqy, map_zero])
  exact ⟨⟨x, hpx⟩, Subtype.ext hx⟩

theorem kernelMap_bijective (hf : Function.Bijective f) (hg : Function.Injective g) :
    Function.Bijective (kernelMap p q f g h) :=
  ⟨fun _ _ hxy => Subtype.ext (hf.1 (congrArg Subtype.val hxy)),
    kernelMap_surjective p q f g h hf.2 hg⟩

theorem kernelMap_surjective_of_split (s : B →+ A) (t : D →+ C)
    (hs : p.comp s = AddMonoidHom.id B) (ht : f.comp s = t.comp g)
    (hf : Function.Surjective f) : Function.Surjective (kernelMap p q f g h) := by
  intro y
  obtain ⟨x, hx⟩ := hf y.val
  have hpx : p (s (p x)) = p x := DFunLike.congr_fun hs (p x)
  have hqy : q y.val = 0 := y.property
  have hgpx : g (p x) = 0 := by
    have he : q (f x) = g (p x) := DFunLike.congr_fun h x
    rw [← he, hx, hqy]
  refine ⟨⟨x - s (p x), by change p (x - s (p x)) = 0; rw [map_sub, hpx, sub_self]⟩, ?_⟩
  apply Subtype.ext
  change f (x - s (p x)) = y.val
  have he : f (s (p x)) = t (g (p x)) := DFunLike.congr_fun ht (p x)
  rw [map_sub, he, hgpx, map_zero, sub_zero, hx]

end Kernel

section Split

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p : A →+ B) (s : B →+ A) (h : p.comp s = AddMonoidHom.id B)

def splitAddEquiv : A ≃+ p.ker × B where
  toFun x := (⟨x - s (p x), by
    have hx : p (s (p x)) = p x := DFunLike.congr_fun h (p x)
    simp [map_sub, hx]⟩, p x)
  invFun x := x.1.val + s x.2
  left_inv x := sub_add_cancel x _
  right_inv x := by
    have hx : p x.1.val = 0 := x.1.property
    have hs : p (s x.2) = x.2 := DFunLike.congr_fun h x.2
    have hp : p (x.1.val + s x.2) = x.2 := by rw [map_add, hx, hs, zero_add]
    exact Prod.ext (Subtype.ext (by dsimp; rw [hp, add_sub_cancel_right])) hp
  map_add' x y := Prod.ext
    (Subtype.ext (by
      change x + y - s (p (x + y)) = (x - s (p x)) + (y - s (p y))
      simp only [map_add]
      abel))
    (map_add p x y)

end Split

end Bost.Analytic
