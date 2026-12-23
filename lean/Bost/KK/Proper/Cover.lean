module

public import Bost.KK.Proper.Slice
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

open scoped Classical Pointwise
open Set Topology

namespace Bost.KK.Proper

open Analytic Orbit

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ProperSMul G Y]

structure Patch (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] (Y : Type u) [TopologicalSpace Y] [MulAction G Y] where
  slice : Slice G Y
  value : C(Y,ℝ)
  bounded : ∀ y, value y ∈ Icc (0 : ℝ) 1
  invariant : ∀ (g : G) y, value (g • y) = value y
  supported : ∀ y, y ∉ slice.saturation → value y = 0

local notation "Q" => Quotient (MulAction.orbitRel G Y)
local notation "π" => Quotient.mk (MulAction.orbitRel G Y)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [TopologicalSpace Y] [ProperSMul G Y] in
theorem class_smul (g : G) (y : Y) : π (g • y) = π y :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,rfl⟩)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [ProperSMul G Y] in
theorem compact_quotient (K : Set Y) (hK : IsCompact K) (h : ∀ y : Y, ∃ g : G, g⁻¹ • y ∈ K) :
    CompactSpace Q := by
  have hu : (Set.univ : Set Q) = π '' K := by
    ext q
    refine iff_of_true (mem_univ _) ?_
    induction q using Quotient.inductionOn with
    | _ y =>
      obtain ⟨g,hg⟩ := h y
      exact ⟨g⁻¹ • y,hg,class_smul _ _⟩
  exact ⟨hu.symm ▸ (hK.image continuous_quot_mk)⟩

theorem patch_at [CompactSpace Q] (y : Y) : ∃ p : Patch G Y, p.value y = 1 := by
  obtain ⟨s,hy⟩ := exists_slice (G := G) y
  have ho : IsOpen (π '' s.patch) := MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ s.opened
  have hd : Disjoint (π '' s.patch)ᶜ {π y} :=
    disjoint_singleton_right.mpr (not_not.mpr ⟨y,hy,rfl⟩)
  obtain ⟨f,hf,h1,hb⟩ := exists_continuous_zero_one_of_isClosed ho.isClosed_compl isClosed_singleton hd
  refine ⟨⟨s,⟨fun z => f (π z),f.continuous.comp continuous_quotient_mk'⟩,fun z => hb (π z),?_,?_⟩,
    h1 (mem_singleton _)⟩
  · intro g z
    exact congrArg f (class_smul g z)
  · intro z hz
    apply hf
    rintro ⟨x,hx,he⟩
    obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact he.symm)
    exact hz (hg ▸ s.stable g (s.patch_subset hx))

theorem finite_cover (K : Set Y) (hK : IsCompact K) (h : ∀ y : Y, ∃ g : G, g⁻¹ • y ∈ K) :
    ∃ F : Finset (Patch G Y), ∀ y, ∃ p ∈ F, 1 / 2 < p.value y := by
  have := compact_quotient K hK h
  let W := fun p : Patch G Y => {y : Y | 1 / 2 < p.value y}
  have ho : ∀ p, IsOpen (W p) := fun p => isOpen_lt continuous_const p.value.continuous
  have hc : K ⊆ ⋃ p, W p := by
    intro y _
    obtain ⟨p,hp⟩ := patch_at (G := G) y
    exact mem_iUnion.mpr ⟨p,show 1 / 2 < p.value y by rw [hp]; norm_num⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover W ho hc
  refine ⟨F,fun y => ?_⟩
  obtain ⟨g,hg⟩ := h y
  obtain ⟨p,hp,hv⟩ := mem_iUnion₂.mp (hF hg)
  exact ⟨p,hp,by rw [← p.invariant g⁻¹ y]; exact hv⟩

end Bost.KK.Proper
