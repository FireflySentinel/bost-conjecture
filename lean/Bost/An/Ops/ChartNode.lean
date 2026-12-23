module

public import Bost.An.Ops.Trace
public import Bost.An.Ops.Chart

@[expose] public section

noncomputable section
namespace Bost.An.Rows.Chart
open Ops Ops.Node Ops.Fiber Gr
variable {H : Type} [Group H] (x : Chart H) (t : Fin x.m → ℝ) (ht : Interior t)

def node : Node H where
  v i := if i ≤ 0 then x.v t i else (i:ℝ)
  cuts := by
    obtain ⟨k,hk,hv⟩ := (x.ordered ht).past
    refine ⟨strictMono_int_of_lt_succ fun i => ?_,k,by simpa [hk] using hv⟩
    by_cases hi : i+1 ≤ 0
    · simpa [hi,show i ≤ 0 by omega] using (x.ordered ht).inc (i+1) hi
    by_cases he : i = 0
    · simp [he]
    simp [hi,show ¬ i ≤ 0 by omega]
  l := 0
  hl := le_rfl
  c := 1
  b := x.b
  tame := x.tame

theorem node_tail : (x.node t ht).Tail := by
  intro i hi
  change 0 ≤ i at hi
  change x.b i = x.b 0
  simp [b,min_eq_right hi]

theorem node_value {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {C : Conn H} {p : H → A} (f : space.relative C p) :
    (x.node t ht).center f x.mark = f.val.val (x.toRow t ht) := by
  let y := x.node t ht
  have hm : ∀ i ∈ x.mark, i ≤ y.l := fun i hi => (x.old i hi).le
  have he := y.read_center f _ hm
  rw [show y.v y.l = 0 by simp [y,node],Kernel.cut_one (by norm_num : (0:ℝ) ≤ 2),one_smul] at he
  rw [← he,read_eq y _ hm]
  obtain ⟨j,hj,hv⟩ := (x.ordered ht).past
  apply (space.test f.val).locality _ _ j
  refine ⟨?_,hj,?_,hv.le,?_,?_⟩
  · simp [row,Row.atCut,y,node,toRow]
  · simpa [row,Row.atCut,y,node,toRow,hj,Reidx.shift_apply] using hv.le
  · intro i _ hi; simp [row,Row.atCut,y,node,toRow,hi,Reidx.shift_apply]
  intro i _ hi
  simp [row,Row.atCut,y,node,toRow,History.atCut,min_eq_left hi]

variable {x t ht} {m : ℕ} {a : Fin m → H} {u : Times m} {y : Node H}

theorem run_clock (h : Run (x.node t ht) y a u) (i : ℤ) (hi : i ≤ m) :
    y.v i = x.clock t u i := by
  by_cases he : i ≤ 0
  · rw [(Node.reach h.reach).1.cuts i he,x.clock_old _ _ he]
    exact ite_eq_left he
  let j : Fin m := ⟨(i-1).toNat,by omega⟩
  have he' : i = pos j := by simp only [pos,j]; omega
  rw [he',clock_nonneg _ _ _ (by omega),time_pos]
  simpa [node,pos] using (h.coords j).1

omit [Group H] in
theorem letters_snoc (a : Fin m → H) (g : H) :
    List.ofFn (Fin.snoc a g) = List.ofFn a ++ [g] := by
  rw [List.ofFn_succ',List.concat_eq_append]
  simp

theorem run_path (h : Run (x.node t ht) y a u) (g : H) (i : ℤ) (hi : i ≤ m) :
    y.b i = x.path (Fin.snoc a g) i := by
  by_cases he : i ≤ 0
  · rw [(Node.reach h.reach).1.labels i he,path,ite_eq_left he]
    rfl
  let j : Fin m := ⟨(i-1).toNat,by omega⟩
  rw [path,ite_eq_right he,walk,letters_snoc,List.take_append_of_le_length
    (by simp; omega)]
  have hj := (h.coords j).2
  change y.b (0+j.val+1) = 1 * _ at hj
  rwa [one_mul,show (0:ℤ)+j.val+1 = i by simp only [j]; omega,
    show j.val+1 = i.toNat by simp only [j]; omega] at hj

end Bost.An.Rows.Chart
