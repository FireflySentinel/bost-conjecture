import Bost.An.Ops.NodeD

/-! # Choosing coordinates for the diagonal derivative -/
noncomputable section
open Function Filter Topology
namespace Bost.An.Ops.Node
open Gr space Kernel
variable {H : Type} {x : Node H} {S : Finset ℤ} {k : ℤ}

structure Neighborhood (x : Node H) (S : Finset ℤ) (k : ℤ) : Prop where
  old : ∀ i ∈ S, i ≤ x.l
  interval : Finset.Icc k x.l ⊆ S
  left : x.v k < x.v x.l - 1
  jumps : x.tame.toFinset ⊆ S

theorem neighborhood (hx : x.Tail) : ∃ S k, x.Neighborhood S k := by
  obtain ⟨k,hk⟩ := x.cuts.past
  obtain ⟨S,hS,hj⟩ := cover hx
  refine ⟨S ∪ Finset.Icc k x.l,k,⟨?_,Finset.subset_union_right,?_,hj.trans
    Finset.subset_union_left⟩⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact hS.old i hi
    exact (Finset.mem_Icc.mp hi).2
  linarith [x.cuts.strict.monotone x.hl]

namespace Neighborhood
variable (h : x.Neighborhood S k)
include h

theorem lt : k < x.l := x.cuts.strict.lt_iff_lt.mp (by linarith [h.left])

theorem covers : x.Covers S := by
  refine ⟨h.old,h.interval (Finset.mem_Icc.mpr ⟨h.lt.le,le_rfl⟩),?_⟩
  intro i hi he
  exact h.interval (Finset.mem_Icc.mpr
    ⟨(x.cuts.strict.lt_iff_lt.mp (by linarith [h.left] : x.v k < x.v i)).le,he.le⟩)

theorem perturb (i : ℤ) : ∀ᶠ t in 𝓝 (x.v i), ∃ h' : OpenCuts (update x.v i t),
    (x.adapt _ h').Covers S := by
  have hc (j : ℤ) : Continuous (fun t => update x.v i t j) := by
    by_cases hj : j = i <;> simp [hj] <;> fun_prop
  have hp : ∀ᶠ t in 𝓝 (x.v i), update x.v i t k < update x.v i t x.l - 1 :=
    (isOpen_lt (hc k) ((hc x.l).sub continuous_const)).eventually_mem (by simpa using h.left)
  filter_upwards [hp,x.cuts.perturb i] with t ht h'
  refine ⟨h',?_⟩
  exact covers (x:=x.adapt _ h') (k:=k) ⟨h.old,h.interval,ht,h.jumps⟩

end Neighborhood
end Bost.An.Ops.Node
