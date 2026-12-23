module

public import Bost.KK.Orbit.Cosets
public import Mathlib.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open scoped Classical Pointwise
open Set Topology

namespace Bost.KK.Proper

open Analytic Orbit

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ProperSMul G Y]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem compact_stabilizer (x : Y) : IsCompact (MulAction.stabilizer G x : Set G) := by
  let f : G × Y → Y × Y := fun p => (p.1 • p.2,p.2)
  have hp : IsProperMap f := ProperSMul.isProperMap_smul_pair
  have he : (MulAction.stabilizer G x : Set G) = Prod.fst '' (f ⁻¹' {(x,x)}) := by
    ext g
    constructor
    · intro hg
      exact ⟨(g,x),Prod.ext (MulAction.mem_stabilizer_iff.mp hg) rfl,rfl⟩
    · rintro ⟨⟨a,y⟩,h,rfl⟩
      change (a • y,y) = (x,x) at h
      obtain ⟨ha,hy⟩ := Prod.mk.inj h
      subst y
      exact ha
  rw [he]
  exact (hp.isCompact_preimage isCompact_singleton).image continuous_fst

structure Slice (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Y : Type u) [TopologicalSpace Y] [MulAction G Y] where
  index : CompactOpenStage G
  patch : Set Y
  opened : IsOpen patch
  sep : ∀ {y}, y ∈ patch → ∀ (g : G), g • y ∈ patch → g ∈ liftOpenSubgroup G index.val

omit [SecondCountableTopology G] in
theorem exists_slice (x : Y) : ∃ s : Slice G Y, x ∈ s.patch := by
  obtain ⟨U,hU⟩ := exists_compactOpenStage_containing _ (compact_stabilizer (G := G) x)
  let H := liftOpenSubgroup G U.val
  let f : G × Y → Y × Y := fun p => (p.1 • p.2,p.2)
  let B := f '' (Prod.fst ⁻¹' (H : Set G)ᶜ)
  have hB : IsClosed B := (show IsProperMap f from ProperSMul.isProperMap_smul_pair).isClosedMap _
    (H.isOpen.isClosed_compl.preimage continuous_fst)
  have hx : (x,x) ∈ Bᶜ := by
    rintro ⟨⟨g,y⟩,hg,hg'⟩
    change (g • y,y) = (x,x) at hg'
    obtain ⟨h,hy⟩ := Prod.mk.inj hg'
    subst y
    exact hg (hU (MulAction.mem_stabilizer_iff.mpr h))
  obtain ⟨P,Q,hP,hxP,hQ,hxQ,h⟩ := mem_nhds_prod_iff'.mp (hB.isOpen_compl.mem_nhds hx)
  refine ⟨⟨U,P ∩ Q,hP.inter hQ,?_⟩,hxP,hxQ⟩
  intro y hy g hg
  by_contra hn
  exact h (show (g • y,y) ∈ P ×ˢ Q from ⟨hg.1,hy.2⟩) ⟨(g,y),hn,rfl⟩

end Bost.KK.Proper
