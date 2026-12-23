module

public import Bost.KK.Proper.Neighborhood

@[expose] public noncomputable section

open scoped Classical Pointwise
open Set Topology

namespace Bost.KK.Proper

open Analytic Orbit

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ProperSMul G Y]

namespace Slice

variable (s : Slice G Y)

abbrev subgroup : OpenSubgroup G := liftOpenSubgroup G s.index.val

abbrev T : Type := Cosets s.subgroup

def piece (i : s.T) : Set Y := { y | ∃ g : G, g • origin s.subgroup = i ∧ g⁻¹ • y ∈ s.patch }

def saturation : Set Y := ⋃ i, s.piece i

omit [LocallyCompactSpace G] [T2Space G] in
theorem piece_open (i : s.T) : IsOpen (s.piece i) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨g,rfl,hg⟩
  exact ⟨_,fun _ h => ⟨g,rfl,h⟩,s.opened.preimage (continuous_const_smul g⁻¹),hg⟩

omit [LocallyCompactSpace G] [T2Space G] [ProperSMul G Y] in
theorem smul_piece (g : G) (i : s.T) {y : Y} (hy : y ∈ s.piece i) : g • y ∈ s.piece (g • i) := by
  obtain ⟨k,rfl,hk⟩ := hy
  refine ⟨g*k,mul_smul _ _ _,?_⟩
  rw [mul_inv_rev,mul_smul,inv_smul_smul]
  exact hk

omit [LocallyCompactSpace G] [T2Space G] [ProperSMul G Y] in
theorem piece_unique {y : Y} {i j : s.T} (hi : y ∈ s.piece i) (hj : y ∈ s.piece j) : i = j := by
  obtain ⟨a,rfl,ha⟩ := hi
  obtain ⟨b,rfl,hb⟩ := hj
  have h : b⁻¹*a ∈ s.subgroup :=
    s.sep ha (b⁻¹*a) (by rw [mul_smul,smul_inv_smul]; exact hb)
  have he := fixes_origin s.subgroup _ h
  rw [mul_smul] at he
  exact (inv_smul_eq_iff.mp he)

omit [LocallyCompactSpace G] [T2Space G] [ProperSMul G Y] in
theorem patch_subset : s.patch ⊆ s.saturation := by
  intro y hy
  exact mem_iUnion.mpr ⟨origin s.subgroup,1,one_smul _ _,by simpa using hy⟩

omit [LocallyCompactSpace G] [T2Space G] [ProperSMul G Y] in
theorem stable (g : G) {y : Y} (hy : y ∈ s.saturation) : g • y ∈ s.saturation := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨_,s.smul_piece g i hi⟩

omit [LocallyCompactSpace G] [T2Space G] in
theorem isOpen_saturation : IsOpen s.saturation := isOpen_iUnion s.piece_open

end Slice

end Bost.KK.Proper
