import Bost.An.Ops.Action

/-! # A fixed itinerary in absolute coordinates -/
noncomputable section
open Function
namespace Bost.An.Ops
open Gr
variable {H : Type} {A : Type*} [NormedRing A]

namespace History
variable {b : ℤ → H}

def atCut (b : ℤ → H) (hb : Tame b) (l : ℤ) : History H where
  b i := b (min i 0 + l)
  tame := by
    refine (hb.preimage (add_left_injective l).injOn).subset ?_
    intro j hj
    by_cases h : j < 0
    · change b (j+l) ≠ b (j+l+1)
      rw [add_right_comm j l 1]
      simpa only [Set.mem_ofPred_eq,min_eq_left h.le,min_eq_left (by omega : j+1 ≤ 0)] using hj
    simp only [Set.mem_ofPred_eq,min_eq_right (by omega : 0 ≤ j),
      min_eq_right (by omega : 0 ≤ j+1),ne_eq,not_true_eq_false] at hj
  tail i hi := by simp [min_eq_right hi]

theorem next_atCut (hb : Tame b) (l : ℤ) :
    (atCut b hb l).next (b (l+1)) = atCut b hb (l+1) := by
  have he : ((atCut b hb l).next (b (l+1))).b = (atCut b hb (l+1)).b := by
    funext i
    change (if i+1 ≤ 0 then b (min (i+1) 0+l) else b (l+1)) = b (min i 0 + (l+1))
    split <;> congr 1 <;> omega
  exact (by
    generalize (atCut b hb l).next (b (l+1)) = x at *
    generalize atCut b hb (l+1) = y at *
    cases x; cases y; congr)

end History

def Before (v : ℤ → ℝ) (l : ℤ) := Ordered (v ∘ Reidx.shift l)

theorem Before.next {v : ℤ → ℝ} {l : ℤ} (hv : Before v l) (ht : v l < v (l+1)) :
    Before v (l+1) := by
  have h := Ordered.advance hv (t := v (l+1)) (by simpa [Function.comp,Reidx.shift] using ht)
  have he : update (v ∘ Reidx.shift l) 1 (v (l+1)) ∘ Reidx.shift 1 =
      v ∘ Reidx.shift (l+1) := by
    have eq : v (l+1) = (v ∘ Reidx.shift l) 1 := congrArg v (add_comm _ _)
    rw [eq, update_eq_self]
    funext i
    change v (i+1+l) = v (i+(l+1))
    congr 1; omega
  rwa [he] at h

def Row.atCut (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ) (l : ℤ) (hv : Before v l)
    (c : H) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ l) : Row H where
  x := History.atCut b hb l
  c := c
  v := v ∘ Reidx.shift l
  hv := hv
  I := I.image (·-l)
  old := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact sub_nonpos.mpr (hI k hk)

def State.atCut (f : State H A) (b : ℤ → H) (hb : Tame b) (l : ℤ) (c : H) :=
  pull (Reidx.shift l) (f (History.atCut b hb l) c)

theorem State.atCut_apply (f : State H A) (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ)
    (l : ℤ) (hv : Before v l) (c : H) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ l) :
    f.atCut b hb l c v I = f.read (Row.atCut b hb v l hv c I hI) := by
  rw [atCut,pull,push_shift_apply]; rfl

theorem State.front_atCut (f : State H A) (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ)
    (l : ℤ) :
    push (Reidx.shift l) (f.front (History.atCut b hb l) (b (l+1)) (v ∘ Reidx.shift l)) =
      f.atCut b hb (l+1) (b (l+1)) v := by
  rw [State.front,History.next_atCut,pull,← push_comp,State.atCut,pull]
  have hh (i : ℤ) : (Reidx.shift l).comp (Reidx.shift 1) i = Reidx.shift (l+1) i := by
    change i+1+l = i+(l+1); omega
  have he : (v ∘ Reidx.shift l) ∘ Reidx.shift 1 = v ∘ Reidx.shift (l+1) :=
    funext fun i => congrArg v (hh i)
  rw [he,push_ext hh]

end Bost.An.Ops
