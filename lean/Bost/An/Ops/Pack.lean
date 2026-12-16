import Bost.An.Ops.Fubini
import Bost.An.Ops.Node

/-! # From nested integrals to sums over complete paths -/
noncomputable section
open MeasureTheory
namespace Bost.An.Ops.Fiber
open Node
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def Packed (p : H → A) (f : Node H → A) : ∀ m : ℕ, Node H → A →
    (Letters H m → Times m → A) → Prop
  | 0,x,w,F => HasSum (fun g : H => F (fun _ => g) Fin.elim0) (w * f x)
  | m+1,x,w,F =>
    (∀ (g : H) (t : ℝ), t ≤ x.v x.l → ∀ a u, F (Fin.cons g a) (Fin.cons t u) = 0) ∧
    ∀ (g : H) (t : ℝ), x.v x.l < t →
      Packed p f m (x.advance (x.c*g) t) (w*p g) (fun a u => F (Fin.cons g a) (Fin.cons t u))

variable [Countable H] [CompleteSpace A] {p : H → A} {f : Node H → A} {m : ℕ}
  {w a : A} {x : Node H} {F : Letters H m → Times m → A}

theorem packed_eq (h : Packed p f m x w F) (ha : (tree p).Iter m x f a) (hf : Absolute F) :
    (∑' g, ∫ u, F g u) = w * a := by
  induction m generalizing x a w with
  | zero =>
    rw [Packed] at h
    rw [Transition.Iter] at ha
    rw [← ha,← h.tsum_eq]
    let e : H ≃ Letters H 0 := (Equiv.funUnique (Fin 1) H).symm
    rw [← e.tsum_eq (fun g => ∫ u, F g u)]
    exact tsum_congr fun g => int_empty _
  | succ n ih =>
    rw [Packed] at h
    rw [Transition.Iter] at ha
    obtain ⟨b,⟨hb,hs⟩,he⟩ := ha
    rw [hf.roll,← (hs.mul_left w).tsum_eq]
    conv_rhs => rw [← (Equiv.mulLeft x.c).tsum_eq]
    refine tsum_congr fun g => ?_
    change _ = w * (p (x.c⁻¹ * (x.c*g)) * ∫ t in Set.Ioi (x.v x.l), b (x.c*g) t)
    erw [inv_mul_cancel_left,← mul_assoc,← integral_const_mul_of_integrable (hb (x.c*g)),← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [(hf.first g).ae] with t ht
    rw [Set.indicator]
    split
    next ht' =>
      exact ih (h.2 g t ht') (he (x.c*g) t ht') ht
    next ht' =>
      have hz := h.1 g t (le_of_not_gt ht')
      simp only [hz,integral_zero,tsum_zero]

end Bost.An.Ops.Fiber
