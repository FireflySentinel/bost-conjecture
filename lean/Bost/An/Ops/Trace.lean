import Bost.An.Ops.Run
import Bost.An.Ops.Cover

/-! # Identification of the coordinates recorded along a run -/
noncomputable section
namespace Bost.An.Ops.Fiber
open Node
variable {H : Type} [Group H] {m : ℕ} {x y : Node H} {a : Fin m → H} {u : Times m}

theorem Run.reach (h : Run x y a u) : (tree (fun _ : H => (1:ℝ))).Reach m x y := by
  induction h with
  | nil => rw [Transition.Reach]
  | @cons n x y g t a u ht _ ih =>
    rw [Transition.Reach]
    exact ⟨x.c*g,t,ht,ih⟩

theorem Run.last (h : Run x y a u) : y.c = x.c * (List.ofFn a).prod := by
  induction h with
  | nil => simp
  | cons ht _ ih =>
    rw [ih,advance,dite_eq_left ht,List.ofFn_cons,List.prod_cons]
    exact mul_assoc _ _ _

theorem Run.coords (h : Run x y a u) (i : Fin m) :
    y.v (x.l+i.val+1) = u i ∧
    y.b (x.l+i.val+1) = x.c * ((List.ofFn a).take (i.val+1)).prod := by
  induction h with
  | nil => exact Fin.elim0 i
  | @cons n x y g t a u ht h ih =>
    have hp := (Node.reach h.reach).1
    obtain ⟨hl,hc,hb,_⟩ := x.advanced (x.c*g) ht
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.cast_zero,add_zero,Fin.cons_zero,List.ofFn_cons]
      rw [hp.cuts _ hl.ge,hp.labels _ hl.ge,hb]
      simp [advance,ht,times]
    | succ i =>
      have hh := ih i
      rw [hl,hc] at hh
      rw [Fin.val_succ,show x.l + ((i.val+1:ℕ):ℤ) + 1 = x.l+1+i.val+1 by omega,
        Fin.cons_succ,List.ofFn_cons,List.take_succ_cons,List.prod_cons,← mul_assoc]
      exact hh

theorem Run.strict (h : Run x y a u) : Fiber.strict (x.v x.l) u := by
  refine ⟨fun i j hij => ?_,fun i => ?_⟩
  · rw [← (h.coords i).1,← (h.coords j).1]
    exact y.cuts.strict (by omega)
  rw [← (h.coords i).1,← (Node.reach h.reach).1.cuts _ le_rfl]
  exact y.cuts.strict (by omega)

end Bost.An.Ops.Fiber
