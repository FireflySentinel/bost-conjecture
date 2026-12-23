module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Tactic.Abel

@[expose] public section

namespace Bost.Analytic

section Kernel

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (p : A →+ B) (q : C →+ D) (f : A →+ C) (g : B →+ D)
    (h : q.comp f = g.comp p)

def kernelMap : p.ker →+ q.ker where
  toFun x := ⟨f x.val, by
    have hx : p x.val = 0 := x.property
    change (q.comp f) x.val = 0
    rw [h]
    change g (p x.val) = 0
    rw [hx, map_zero]⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.val y.val)

end Kernel

end Bost.Analytic
