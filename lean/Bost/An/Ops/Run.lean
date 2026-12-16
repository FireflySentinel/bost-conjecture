import Bost.An.Ops.Pack

/-! # Recording the letters and times of a continuation -/
noncomputable section
namespace Bost.An.Ops.Fiber
open Node
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

inductive Run : ∀ {m : ℕ}, Node H → Node H → (Fin m → H) → Times m → Prop
  | nil (x : Node H) : Run (m:=0) x x Fin.elim0 Fin.elim0
  | cons {m : ℕ} {x y : Node H} {g : H} {t : ℝ} {a : Fin m → H} {u : Times m}
      (ht : x.v x.l < t) (h : Run (x.advance (x.c*g) t) y a u) :
      Run x y (Fin.cons g a) (Fin.cons t u)

def strict {m : ℕ} (s : ℝ) (u : Times m) := StrictMono u ∧ ∀ i, s < u i

def factor (p : H → A) {m : ℕ} (a : Fin m → H) := ((List.ofFn a).map p).prod

variable {p : H → A} {f : Node H → A} {m : ℕ} {w : A} {x : Node H}
  {F : Letters H m → Times m → A}

omit [NormedAlgebra ℝ A] in
theorem packed_of_run (hz : ∀ g u, ¬ strict (x.v x.l) u → F g u = 0)
    (h : ∀ y a u, Run x y a u →
      HasSum (fun g : H => F (Fin.snoc a g) u) (w * factor p a * f y)) :
    Packed p f m x w F := by
  induction m generalizing x w with
  | zero =>
    rw [Packed]
    have he := h _ _ _ (.nil x)
    have hs (g : H) : Fin.snoc (α:=fun _ : Fin 1 => H) Fin.elim0 g = fun _ => g := by
      funext i
      have : i = Fin.last 0 := by omega
      rw [this,Fin.snoc_last]
    simpa only [hs,factor,List.ofFn_zero,List.map_nil,List.prod_nil,mul_one] using he
  | succ n ih =>
    rw [Packed]
    constructor
    · intro g t ht a u
      apply hz
      exact fun e => ht.not_gt (by simpa using e.2 0)
    intro g t ht
    apply ih
    · intro a u hu
      apply hz
      intro he
      apply hu
      have hm := Fin.strictMono_cons.mp he.1
      rw [advance,dite_eq_left ht]
      simpa [strict,times] using hm.symm
    intro y a u ha
    have he := h y _ _ (.cons (g:=g) ht ha)
    simp only [factor,List.ofFn_cons,List.map_cons,List.prod_cons,← Fin.cons_snoc_eq_snoc_cons,
      mul_assoc] at he ⊢
    exact he

end Bost.An.Ops.Fiber
