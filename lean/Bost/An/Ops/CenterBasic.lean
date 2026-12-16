import Bost.An.Ops.Center

/-! # Horizontality of a centered column -/
noncomputable section
namespace Bost.An.Ops.Node
open Gr Kernel space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}

structure Covers (x : Node H) (S : Finset ℤ) : Prop where
  old : ∀ i ∈ S, i ≤ x.l
  here : x.l ∈ S
  recent : ∀ i, x.v x.l - 1 < x.v i → i < x.l → i ∈ S

theorem center_horizontal {x : Node H} (u : relative C p) {S : Finset ℤ} (hs : x.Covers S)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    interior S (x.center u) I = 0 := by
  have hh (i : ℤ) (h : i ∈ S) :
      HasSum (fun J : Column => ins i (terminal x.l (J.move x.l)) I • x.column u J)
        (ins i (x.center u) I) := by
    simp only [ins_apply]
    by_cases he : i ∈ I
    · simp [he]
    simp only [he,ite_false]
    have hj : ∀ j ∈ insert i I, j ≤ x.l := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hs.old _ h
      exact hi _ hj
    refine ((x.center_sum u _ hj).const_smul _).congr_fun fun J => ?_
    rw [smul_assoc]
  rw [interior_apply,Gr.sum_apply]
  refine (hasSum_sum hh).unique ?_
  have he : (fun J : Column => ∑ i ∈ S, ins i (terminal x.l (J.move x.l)) I • x.column u J) =
      fun _ => (0:A) := by
    funext J
    rw [← Finset.sum_smul,← Gr.sum_apply,← interior_apply]
    by_cases h : x.column u J = 0
    · rw [h,smul_zero]
    rw [interior_terminal hs.here (fun j hj => hs.recent j (x.recent_column u J h j hj).1
      (x.recent_column u J h j hj).2),Gr.zero_apply,zero_smul]
  rw [he]
  exact hasSum_zero

end Bost.An.Ops.Node
