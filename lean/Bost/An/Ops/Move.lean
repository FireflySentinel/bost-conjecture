import Bost.An.Ops.BasicK
import Bost.An.Ops.WordK

/-! # Shifting the time origin of iterated integrals -/
noncomputable section
open MeasureTheory Function
namespace Bost.An.Ops.Node
open Gr
variable {H : Type} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def move (x : Node H) (t : ℝ) : Node H :=
  {x with v := Gr.translate x.v t
          cuts := by
            obtain ⟨i,hi⟩ := x.cuts.past
            exact ⟨fun _ _ h => add_lt_add_left (x.cuts.strict h) _,
              i,by simp only [Gr.translate]; linarith⟩}

theorem move_next (x : Node H) (t : ℝ) (g : H) {r : ℝ} (hr : x.v x.l < r) :
    (x.move t).advance g (r+t) = (x.advance g r).move t := by
  have he : (x.move t).v (x.move t).l < r+t := add_lt_add_left hr _
  rw [advance,dite_eq_left he,advance,dite_eq_left hr]
  simp only [move]
  congr 1
  funext i
  simp only [times,Gr.translate]
  split <;> ring

variable [Group H] {p : H → A} {n : ℕ} {F : Node H → A} {a : A} {x : Node H}

theorem move_iter (t : ℝ) (h : (tree p).Iter n (x.move t) F a) :
    (tree p).Iter n x (fun y => F (y.move t)) a := by
  induction n generalizing x a with
  | zero => exact h
  | succ n ih =>
    rw [Transition.Iter] at h ⊢
    obtain ⟨f,⟨hf,hs⟩,he⟩ := h
    have hp := (measurePreserving_add_right volume t).restrict_preimage
      (measurableSet_Ioi (a:=x.v x.l + t))
    rw [show (fun r => r+t) ⁻¹' Set.Ioi (x.v x.l+t) = Set.Ioi (x.v x.l) by ext; simp] at hp
    refine ⟨fun g r => f g (r+t),⟨fun g => (hp.integrable_comp
      (g:=f g) (hf g).aestronglyMeasurable).mpr (hf g),?_⟩,?_⟩
    · refine hs.congr_fun fun g => ?_
      rw [show (tree p).time x = x.v x.l from rfl,
        hp.integral_comp (MeasurableEquiv.addRight t).measurableEmbedding]
      rfl
    intro g r hr
    apply ih
    rw [show (tree p).next x g r = x.advance g r from rfl,← move_next x t g hr]
    exact he g (r+t) (add_lt_add_left hr _)

omit [NormedRing A] [NormedAlgebra ℝ A] in
theorem reach_jumps {y : Node H} (h : (tree p).Reach n x y) :
    y.tame.toFinset ⊆ x.tame.toFinset ∪ Finset.Icc x.l (x.l+n) := by
  induction n generalizing x with
  | zero =>
    rw [Transition.Reach] at h
    subst y
    exact Finset.subset_union_left
  | succ n ih =>
    rw [Transition.Reach] at h
    obtain ⟨g,t,ht,h⟩ := h
    intro j hj
    have h' : x.v x.l < t := ht
    have hm := ih h hj
    change j ∈ (x.advance g t).tame.toFinset ∪ Finset.Icc (x.advance g t).l
      ((x.advance g t).l+n) at hm
    simp only [advance,dite_eq_left h',Finset.mem_union,Finset.mem_Icc,
      Set.Finite.mem_toFinset,Set.mem_ofPred_eq] at hm ⊢
    rcases hm with hm|hm
    · by_cases he : j < x.l
      · exact Or.inl (x.tame.mem_toFinset.mpr (by change x.b j ≠ x.b (j+1); simpa [letters,he.le,show j+1 ≤ x.l by omega] using hm))
      by_cases hq : j = x.l
      · right; omega
      simp [letters,show ¬ j ≤ x.l by omega,show ¬ j+1 ≤ x.l by omega] at hm
    right
    omega

end Bost.An.Ops.Node
