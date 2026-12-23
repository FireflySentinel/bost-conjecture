module

public import Bost.LieQuotient.Defs
public import Bost.LieQuotient.Yamabe.CompactTrap
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient

universe u

theorem exists_compact_normal_noSmallSubgroups (H : Type u) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    (hH : CompactSpace (H ⧸ Subgroup.connectedComponentOfOne H)) :
    ∃ C : Subgroup H, ∃ _ : C.Normal, IsCompact (C : Set H) ∧ NoSmallSubgroups (H ⧸ C) := by
  obtain ⟨N, hNc, hNn, W₀, hW₀, hW⟩ := exists_compact_trap H
  set G' := Subgroup.normalizer (N : Set H) with hG'
  have hG'o : IsOpen (G' : Set H) := Subgroup.isOpen_of_mem_nhds G' hNn
  have hcomp : Subgroup.connectedComponentOfOne H ≤ G' := fun x hx =>
    (IsClopen.connectedComponent_subset ⟨Subgroup.isClosed_of_isOpen G' hG'o, hG'o⟩
      G'.one_mem) hx
  have := hH
  have : DiscreteTopology (H ⧸ G') := QuotientGroup.discreteTopology hG'o
  have hcont : Continuous (Subgroup.quotientMapOfLE hcomp) :=
    continuous_id.quotient_map' _
  have hsurj : Function.Surjective (Subgroup.quotientMapOfLE hcomp) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk g, rfl⟩
  have : CompactSpace (H ⧸ G') := ⟨by rw [← hsurj.range_eq]; exact isCompact_range hcont⟩
  have : Finite (H ⧸ G') := finite_of_compact_of_discrete
  set W : Set H := ⋂ q : H ⧸ G', {w : H | (Quotient.out q)⁻¹ * w * Quotient.out q ∈ W₀}
    with hWdef
  have hWn : W ∈ 𝓝 (1 : H) := by
    refine Filter.iInter_mem.mpr fun q => ?_
    have hc : Continuous fun w : H => (Quotient.out q)⁻¹ * w * Quotient.out q := by fun_prop
    have := hc.tendsto (1 : H)
    simp only [mul_one, inv_mul_cancel] at this
    exact this hW₀
  have hCc : IsCompact (N.normalCore : Set H) := by
    refine hNc.of_isClosed_subset ?_ (Subgroup.normalCore_le N)
    have : (N.normalCore : Set H) = ⋂ b : H, (fun a => b * a * b⁻¹) ⁻¹' (N : Set H) := by
      ext a
      simp [Subgroup.normalCore]
    rw [this]
    exact isClosed_iInter fun b => hNc.isClosed.preimage (by fun_prop)
  refine ⟨N.normalCore, inferInstance, hCc, QuotientGroup.mk '' W, ?_, ?_⟩
  · simpa using (QuotientGroup.isOpenMap_coe (N := N.normalCore)).image_mem_nhds hWn
  · intro T hT
    have hS : T.comap (QuotientGroup.mk' N.normalCore) ≤ N.normalCore := by
      intro s hs
      have hsT : (QuotientGroup.mk s : H ⧸ N.normalCore) ∈ T := hs
      obtain ⟨w, hw, hws⟩ := hT hsT
      have hc : w⁻¹ * s ∈ N.normalCore := QuotientGroup.eq.mp hws
      intro b
      set q : H ⧸ G' := QuotientGroup.mk b⁻¹ with hq
      set r : H := Quotient.out q with hr
      have hrq : (QuotientGroup.mk r : H ⧸ G') = QuotientGroup.mk b⁻¹ := by
        rw [hr]; exact Quotient.out_eq' q
      have hg : r⁻¹ * b⁻¹ ∈ G' := QuotientGroup.eq.mp hrq
      have hconjS : r⁻¹ * s * r ∈ N := by
        have hsub := hW ((T.comap (QuotientGroup.mk' N.normalCore)).map
          (MulAut.conj r⁻¹).toMonoidHom) (by
            rintro _ ⟨x, hx, rfl⟩
            have hxT : (QuotientGroup.mk x : H ⧸ N.normalCore) ∈ T := hx
            obtain ⟨w', hw', hwx⟩ := hT hxT
            have hc' : w'⁻¹ * x ∈ N.normalCore := QuotientGroup.eq.mp hwx
            refine ⟨r⁻¹ * w' * r, ?_, r⁻¹ * (w'⁻¹ * x) * r, ?_, ?_⟩
            · exact mem_iInter.mp hw' q
            · simpa using hc' r⁻¹
            · simp [mul_assoc])
        exact hsub ⟨s, hs, by simp⟩
      have hgN := (Subgroup.mem_normalizer_iff''.mp hg (r⁻¹ * s * r)).mp hconjS
      have hb : b = (r⁻¹ * b⁻¹)⁻¹ * r⁻¹ := by group
      rw [hb]
      simpa [mul_assoc] using hgN
    rw [eq_bot_iff]
    intro t ht
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective t
    have := hS ht
    rw [Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff s).mpr this

end Bost.LieQuotient
