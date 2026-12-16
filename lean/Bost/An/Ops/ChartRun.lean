import Bost.An.Ops.LastLetter
import Bost.An.Ops.Matrix

/-! # Relating the end of a run to the target chart -/
noncomputable section
namespace Bost.An.Rows.Chart
open Ops Ops.Node Ops.Fiber Gr Kernel
variable {H : Type} [Group H] {x : Chart H} {t : Fin x.m → ℝ} {ht : Interior t}
  {m : ℕ} {a : Fin m → H} {u : Times m} {y : Node H}

theorem run_length (h : Run (x.node t ht) y a u) : y.l = m := by
  simpa [node] using (Node.reach h.reach).2

theorem run_strict (h : Run (x.node t ht) y a u) : Fiber.strict 0 u := by
  simpa [node] using h.strict

theorem run_late (h : Run (x.node t ht) y a u) (hu : ¬ Interior u) :
    9 < len y.v 0 m := by
  have hs := run_strict h
  have hzero : y.v 0 = 0 := by rw [run_clock h 0 (by omega),clock_zero]
  rw [len,zero_add,hzero,sub_zero]
  by_contra! he
  apply hu
  refine ⟨⟨hs.1.monotone,fun i => ⟨(hs.2 i).le,?_⟩⟩,hs⟩
  have hv := (h.coords i).1
  change y.v (0+i.val+1) = u i at hv
  rw [← hv]
  exact (y.cuts.strict.monotone (by omega : (0:ℤ)+i.val+1 ≤ m)).trans he

theorem run_end (h : Run (x.node t ht) y a u) (g : H) :
    endPt (Fin.snoc a g) = y.c*g := by
  rw [endPt,letters_snoc,h.last]; simp [node]

theorem run_same (h : Run (x.node t ht) y a u) (C : Conn H) (g : H) :
    SameCuts C m y.b (x.path (Fin.snoc a g)) y.v (x.clock t u) := by
  refine sameCuts C y.cuts y.tame (x.tame_path _) (run_path h g) (run_clock h) ?_
  intro i hi
  rw [path,path,ite_eq_right (by omega : ¬ i ≤ 0),ite_eq_right (by omega : ¬ i+1 ≤ 0),
    walk_end _ (by omega),walk_end _ (by omega)]

theorem run_form (h : Run (x.node t ht) y a u) (C : Conn H) (g : H) (P : Piece) :
    P.form C y.b y.v m = P.form C (x.path (Fin.snoc a g)) (x.clock t u) m := by
  have he := run_same h C g
  have hb := x.tame_path (Fin.snoc a g)
  cases P with
  | k => exact he.K_eq y.tame hb m le_rfl (by omega)
  | w => exact he.W_eq y.tame hb m le_rfl (by omega)
  | r => exact he.R_eq y.tame hb m le_rfl (by omega)
  | s => exact he.S_eq y.tame hb m le_rfl (by omega)

theorem Z_mark (x : Chart H) (t : Fin x.m → ℝ) (u : Times m) (g : Letters H m)
    (L : WordLen H) (n ρ ζ : ℝ) :
    Z L n ρ ζ (x.clock t u) (x.path g) x.mark = Z L n ρ ζ (x.v t) x.b x.mark := by
  rw [Z,Z,Wt,Wt]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hm := x.old i hi
  have hn : nbr n ρ (x.clock t u) x.mark i = nbr n ρ (x.v t) x.mark i := by
    unfold nbr
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [x.clock_old _ _ hm.le,x.clock_old _ _ (x.old j hj).le]
  rw [hn,ell,ell,path,path,ite_eq_left hm.le,ite_eq_left (by omega : i+1 ≤ 0)]

end Bost.An.Rows.Chart
