module

public import Bost.Criterion.Simplicial.Cells

@[expose] public noncomputable section

open Set Topology
open scoped Classical Pointwise

namespace Bost.Simplicial

open Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [MulAction G V] [TopologicalSpace V] [DiscreteTopology V] [ContinuousSMul G V]

namespace Ambient

variable (K : Ambient G V) {S : Type u} [TopologicalSpace S] [T2Space S] [MulAction G S]
  [ProperSMul G S] {s : Finset V} [ProperSMul (faceStabilizer G s) S]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [DiscreteTopology V]
  [ContinuousSMul G V] in
theorem isCompact_closedSimplex (t : Finset V) :
    IsCompact {x : K.Space | ∀ v ∉ t, x.val v = 0} := by
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' {x : K.Space | ∀ v ∉ t, x.val v = 0} =
      ⋃ r ∈ t.powerset.filter (· ∈ K.faces),
        {z : V → ℝ | (∀ v, 0 ≤ z v) ∧ (∀ v ∉ r, z v = 0) ∧ ∑ v ∈ r, z v = 1} := by
    ext z
    simp only [mem_iUnion,Finset.mem_filter,Finset.mem_powerset,exists_prop]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨w,hw,ho,hsum⟩ := x.prop.2
      let r := w.filter fun v => x.val v ≠ 0
      have hr : ∑ v ∈ r, x.val v = 1 := (Finset.sum_filter_ne_zero w).trans hsum
      have hn : r.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hr
        exact zero_ne_one hr
      refine ⟨r,⟨fun v hv => ?_,K.down w hw r (Finset.filter_subset _ _) hn⟩,x.prop.1,
        fun v hv => ?_,hr⟩
      · by_contra h
        exact (Finset.mem_filter.mp hv).2 (hx v h)
      · by_contra h
        refine hv (Finset.mem_filter.mpr ⟨?_,h⟩)
        by_contra k
        exact h (ho v k)
    · rintro ⟨r,⟨hr,hf⟩,h0,ho,hsum⟩
      exact ⟨⟨z,h0,r,hf,ho,hsum⟩,fun v hv => ho v fun h => hv (hr h),rfl⟩
  rw [he]
  refine Finset.isCompact_biUnion _ fun r _ => ?_
  refine (isCompact_univ_pi fun _ : V => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ ?_
  · refine IsClosed.and ?_ (IsClosed.and ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
    · exact isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
  · rintro z ⟨h0,ho,hsum⟩ v _
    refine ⟨h0 v,?_⟩
    by_cases hv : v ∈ r
    · exact hsum ▸ Finset.single_le_sum (fun a _ => h0 a) hv
    · rw [ho v hv]
      exact zero_le_one

omit [IsTopologicalGroup G] [T2Space S] in
theorem exists_cellSet_superset (hs : s ∈ K.faces)
    (X : CocompactSubspace G (S × K.Space)) :
    ∃ L : CocompactSubspace (faceStabilizer G s) S, ∀ z ∈ X,
      (∃ g : G, z.2 ∈ K.openSimplex (s.image (g • ·))) → z ∈ K.cellSet s L := by
  obtain ⟨C,hC,hX⟩ := X.exists_isCompact
  obtain ⟨W,hW⟩ := K.exists_vertices (hC.image continuous_snd)
  let E := W.powerset.filter fun t => ∃ h : G, s.image (h⁻¹ • ·) = t
  have hE (t : E) : ∃ h : G, s.image (h⁻¹ • ·) = t.val := (Finset.mem_filter.mp t.prop).2
  choose k hk using hE
  let D : Set S := ⋃ t : E, k t • (Prod.fst '' C)
  have hD : IsCompact D := isCompact_iUnion fun t => (hC.image continuous_fst).smul (k t)
  refine ⟨CocompactSubspace.ofIsCompact hD,fun z hz ⟨g,hg⟩ => ⟨g,hg,?_⟩⟩
  have hx : g⁻¹ • z ∈ X := X.smul_mem g⁻¹ hz
  have ho : g⁻¹ • z.2 ∈ K.openSimplex s := by
    have m := K.smul_mem_openSimplex g⁻¹ hg
    rwa [image_inv_smul_smul] at m
  obtain ⟨h,_,c,hc,he⟩ := hX hx
  have h2 : h • c.2 = g⁻¹ • z.2 := congrArg Prod.snd he
  have h1 : h • c.1 = g⁻¹ • z.1 := congrArg Prod.fst he
  have hc2 : c.2 ∈ K.openSimplex (s.image (h⁻¹ • ·)) := by
    have m := K.smul_mem_openSimplex h⁻¹ ho
    rwa [← h2,inv_smul_smul] at m
  have hm : s.image (h⁻¹ • ·) ∈ E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun v hv => ?_,h,rfl⟩
    exact hW c.2 ⟨c,hc,rfl⟩ v (ne_of_gt ((hc2 v).mpr hv))
  let t : E := ⟨_,hm⟩
  have hu : h * (k t)⁻¹ ∈ faceStabilizer G s := by
    have m := (K.image_eq_iff hs h⁻¹ (k t)⁻¹).mp (hk t).symm
    rwa [inv_inv] at m
  refine ⟨⟨_,hu⟩,mem_univ _,k t • c.1,mem_iUnion.mpr ⟨t,smul_mem_smul_set ⟨c,hc,rfl⟩⟩,?_⟩
  change (h * (k t)⁻¹) • k t • c.1 = g⁻¹ • z.1
  rw [← mul_smul,inv_mul_cancel_right,h1]

omit [ProperSMul (faceStabilizer G s) S] in
theorem exists_cocompact_superset
    (L : CocompactSubspace (faceStabilizer G s) S) :
    ∃ X : CocompactSubspace G (S × K.Space), (K.cellSet s L : Set (S × K.Space)) ⊆ X := by
  have : ProperSMul G (S × K.Space) := properSMul_prod
  obtain ⟨C,hC,hL⟩ := L.exists_isCompact
  refine ⟨CocompactSubspace.ofIsCompact (hC.prod (K.isCompact_closedSimplex s)),?_⟩
  rintro z ⟨g,hg,hz⟩
  obtain ⟨h,_,c,hc,he⟩ := hL hz
  have ho : g⁻¹ • z.2 ∈ K.openSimplex s := by
    have m := K.smul_mem_openSimplex g⁻¹ hg
    rwa [image_inv_smul_smul] at m
  have hf : (h : G)⁻¹ • g⁻¹ • z.2 = g⁻¹ • z.2 :=
    K.smul_openSimplex_eq (inv_mem h.prop) ho
  have h1 : (h : G) • c = g⁻¹ • z.1 := he
  refine ⟨g * h,mem_univ _,(c,g⁻¹ • z.2),⟨hc,fun v hv => ?_⟩,Prod.ext ?_ ?_⟩
  · exact le_antisymm (not_lt.mp fun p => hv ((ho v).mp p)) ((g⁻¹ • z.2).prop.1 v)
  · change (g * (h : G)) • c = z.1
    rw [mul_smul,h1,smul_inv_smul]
  · change (g * (h : G)) • g⁻¹ • z.2 = z.2
    have hh : (h : G) • g⁻¹ • z.2 = g⁻¹ • z.2 := K.smul_openSimplex_eq h.prop ho
    rw [mul_smul,hh,smul_inv_smul]

end Ambient

end Bost.Simplicial
