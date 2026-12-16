import Bost.An.Ops.Rows

/-!
# Realising the cutoff by an extra time coordinate

The operator e advances the extra time by the segment length. Thus
evaluation at zero after extension by χ multiplies the integrand by
χ of the total elapsed time. Inserting the extension between two strings
resets the clock exactly once.
-/
noncomputable section
namespace Bost.An.Ops
open AddMonoid

structure Clock (U V : Type*) [AddCommGroup U] [AddCommGroup V] where
  d : AddMonoid.End U
  D : AddMonoid.End V
  eval : U →+ V
  ext : V →+ U
  slope : V →+ U
  retract : ∀ v, eval (ext v) = v
  chain : ∀ u, eval (d u) = D (eval u)
  diff : ∀ v, d (ext v) = ext (D v) + slope v

namespace Clock
variable {U V : Type*} [AddCommGroup U] [AddCommGroup V] (t : Clock U V)

def applyTo (j : V →+ U) : AddMonoid.End U →+ AddMonoid.End V where
  toFun a := t.eval.comp (a.comp j)
  map_zero' := by ext; exact map_zero t.eval
  map_add' a b := by ext; exact map_add t.eval _ _

@[simp] theorem applyTo_apply (j : V →+ U) (a : AddMonoid.End U) (v : V) :
    t.applyTo j a v = t.eval (a (j v)) := rfl

theorem cut_square : t.applyTo t.ext (t.d * t.d - 1) = t.D * t.D - 1 := by
  ext v
  change t.eval (t.d (t.d (t.ext v)) - t.ext v) = t.D (t.D v) - v
  simp [t.chain,t.retract]

theorem cut_diff (a : AddMonoid.End U) :
    t.D * t.applyTo t.ext a + t.applyTo t.ext a * t.D =
    t.applyTo t.ext (t.d * a + a * t.d) - t.applyTo t.slope a := by
  ext v
  change t.D (t.eval (a (t.ext v))) + t.eval (a (t.ext (t.D v))) =
    t.eval (t.d (a (t.ext v)) + a (t.d (t.ext v))) - t.eval (a (t.slope v))
  simp [t.chain,t.diff, ← add_assoc]

def calculus (e y : AddMonoid.End U) (h : t.d * e + e * t.d = y - 1) :
    Calculus (AddMonoid.End U) (AddMonoid.End V) where
  d := t.d
  e := e
  y := y
  h := t.d * t.d - 1
  D := t.D
  cut := t.applyTo t.ext
  grad := -t.applyTo t.slope
  curvature := (sub_add_cancel _ _).symm
  segment := h
  atZero := t.cut_square
  leibniz _ := by simpa only [sub_eq_add_neg, AddMonoidHom.neg_apply] using t.cut_diff _

end Clock
end Bost.An.Ops
