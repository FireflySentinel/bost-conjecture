import Bost.An.Ops.CenterBasic

/-! # Finite intervals controlling contraction along continuations -/
noncomputable section
namespace Bost.An.Ops.Node
open Gr
variable {H : Type} {x y : Node H} {S : Finset ℤ} {n : ℕ}

def Tail (x : Node H) := ∀ i, x.l ≤ i → x.b i = x.b x.l

theorem cover (hx : x.Tail) : ∃ S : Finset ℤ, x.Covers S ∧ x.tame.toFinset ⊆ S := by
  obtain ⟨k,hk⟩ := x.cuts.past
  have hm := x.cuts.strict.monotone x.hl
  have hk' := x.cuts.strict.lt_iff_lt.mp (by linarith : x.v k < x.v x.l)
  refine ⟨x.tame.toFinset ∪ Finset.Icc k x.l,⟨?_,Finset.mem_union_right _
    (Finset.mem_Icc.mpr ⟨hk'.le,le_rfl⟩),?_⟩,Finset.subset_union_left⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · by_contra! he
      exact x.tame.mem_toFinset.mp h ((hx i he.le).trans (hx (i+1) (by omega)).symm)
    exact (Finset.mem_Icc.mp h).2
  intro i hi he
  exact Finset.mem_union_right _ (Finset.mem_Icc.mpr
    ⟨(x.cuts.strict.lt_iff_lt.mp (by linarith : x.v k < x.v i)).le,he.le⟩)

theorem Covers.range (h : x.Covers S) (n : ℕ) (i : ℤ) (hi : x.l ≤ i) (he : i ≤ x.l+n) :
    i ∈ S ∪ extra x.l n := by
  rcases hi.eq_or_lt with rfl|ha
  · exact Finset.mem_union_left _ h.here
  exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨ha,he⟩)

theorem Covers.extend (h : x.Covers S) (hp : x.Prefix y) (hl : y.l = x.l + n) :
    y.Covers (S ∪ extra x.l n) := by
  refine ⟨fun i hi => (extra_le h.old n i hi).trans hl.ge,h.range n y.l hp.le hl.le,?_⟩
  intro i hi he
  by_cases hx : x.l ≤ i
  · exact h.range n i hx (by omega)
  have hm := y.cuts.strict.monotone hp.le
  rw [hp.cuts x.l le_rfl] at hm
  rw [hp.cuts i (by omega)] at hi
  exact Finset.mem_union_left _ (h.recent i (by linarith) (by omega))

variable {A : Type*} [Group H] {p : H → A}

theorem Covers.jumps (h : x.Covers S) (hj : x.tame.toFinset ⊆ S)
    (hp : (tree p).Reach n x y) : y.tame.toFinset ⊆ S ∪ extra x.l n := by
  intro i hi
  rcases Finset.mem_union.mp (reach_jumps hp hi) with hm|hm
  · exact Finset.mem_union_left _ (hj hm)
  exact h.range n i (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2

theorem tail_reach (h : x.Tail) (hp : (tree p).Reach n x y) : y.Tail := by
  induction n generalizing x with
  | zero =>
    rw [Transition.Reach] at hp
    exact hp ▸ h
  | succ n ih =>
    rw [Transition.Reach] at hp
    obtain ⟨g,t,ht,hp⟩ := hp
    refine ih ?_ hp
    have ht' : x.v x.l < t := ht
    change (x.advance g t).Tail
    rw [advance,dite_eq_left ht']
    intro i hi
    change x.l+1 ≤ i at hi
    simp [letters,show ¬ i ≤ x.l by omega]

end Bost.An.Ops.Node
