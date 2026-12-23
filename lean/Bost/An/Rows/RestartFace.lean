module

public import Bost.An.Rows.Restart

@[expose] public section

noncomputable section
namespace Bost.An.Ops
open Gr Kernel
variable {H : Type*} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {F : State H A}

omit [CompleteSpace A] [Group H] in
theorem Faces.restart (h : Faces F) (hs : Supported F) : Faces F.restart := by
  intro x y k hx c v hv I hI
  let π := collapse k
  have hp : π 0 = 0 := collapse_of_ge hx.old
  let S := x.cuts ∪ y.cuts.image π
  have ha : x.cuts ⊆ S := Finset.subset_union_left
  have hb : y.cuts ⊆ S.biUnion π.fib := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨π i,Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hi),(π.mem_fib _ _).mpr rfl⟩
  have ht : centreTime (v ∘ π) = centreTime v ∘ π := by
    funext i; simp [centreTime,hp]
  change push π (F.restart y c (v ∘ π)) I = _
  rw [push_apply,hs.restart_eq _ _ _ ha]
  simp_rw [hs.restart_eq _ _ _ hb,ht]
  rw [← Finset.smul_sum,pack_push π hp,Function.comp_apply,hp]
  congr 1
  refine Finset.sum_congr rfl fun K hK => ?_
  have ho (i : ℤ) (e : i ∈ K) : i ≤ 0 := by
    have hi : i ∈ S := Finset.mem_of_mem_erase (Finset.mem_powerset.mp hK e)
    rcases Finset.mem_union.mp hi with hi|hi
    · exact x.old hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (collapse_pre hx.old).mpr (y.old hj)
  exact congrArg (fun z : A => terminal 0 K I • z) (h hx c _ hv.centreTime K ho)

end Bost.An.Ops
