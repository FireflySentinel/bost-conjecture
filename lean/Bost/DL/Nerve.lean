module

public import Bost.DL.Flags

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

namespace Chain
open Classical

def vertices (x : ProperBar 𝕜 G ι) : Chain G ι :=
  ⟨{D | ∃ t : I, 0 < (t : ℝ) ∧ D = x.2.1.level t},by
    have hf := locallyFinite_chart.finite_nonempty_inter_compact (isCompact_singleton
      (x := x.1.1))
    refine hf.subset ?_
    rintro D ⟨t,ht,rfl⟩
    exact ⟨x.1.1,⟨fun a ha => x.2.2.2 a (lt_of_lt_of_le ht ha),
      fun a ha => t.2.2.trans (x.2.2.1 a ha)⟩,rfl⟩, by
    rintro D ⟨t,ht,rfl⟩ E ⟨u,hu,rfl⟩
    rcases le_total (t : ℝ) (u : ℝ) with h|h
    · exact Or.inr (fun _ ha => h.trans ha)
    · exact Or.inl (fun _ ha => h.trans ha)⟩

def timeAt (x : ProperBar 𝕜 G ι) (D : Diagram G ι) : I :=
  ⨅ a : ↥D.arrows, (⟨x.1.2 a,x.2.1.nonneg a,x.2.1.le_one a⟩ : I)

theorem le_timeAt (x : ProperBar 𝕜 G ι) (D : Diagram G ι) (s : I) :
    s ≤ timeAt x D ↔ ∀ a ∈ D.arrows, (s : ℝ) ≤ x.1.2 a := by
  rw [timeAt, le_iInf_iff]
  exact ⟨fun h a ha => h ⟨a,ha⟩,fun h a => h a a.2⟩

def clock (x : ProperBar 𝕜 G ι) : (vertices x).times :=
  ⟨fun D => timeAt x D.1,by
    refine ⟨⟨⟨x.2.1.level 1,1,by simp,rfl⟩,?_⟩,?_⟩
    · exact le_antisymm (timeAt x _).2.2 ((le_timeAt _ _ _).mpr fun _ h => h)
    · intro D E h
      exact (le_timeAt _ _ _).mpr fun a ha =>
        (le_timeAt x E.1 _).mp le_rfl a (h ha)⟩

def sectionAt (x : ProperBar 𝕜 G ι) : ((vertices x).face (𝕜 := 𝕜)) × (vertices x).times :=
  (⟨x.1.1,Set.mem_iInter.mpr (by
    rintro ⟨D,t,ht,rfl⟩
    exact ⟨fun a ha => x.2.2.2 a (lt_of_lt_of_le ht ha),
      fun a ha => t.2.2.trans (x.2.2.1 a ha)⟩)⟩,clock x)

theorem assemble_sectionAt (x : ProperBar 𝕜 G ι) :
    (vertices x).assemble (sectionAt x) = x := by
  refine Subtype.ext (Prod.ext rfl (funext fun a => ?_))
  let t : I := ⟨x.1.2 a,x.2.1.nonneg a,x.2.1.le_one a⟩
  change ((vertices x).value (clock x) a : ℝ) = (t : ℝ)
  apply congrArg Subtype.val
  apply le_antisymm
  · apply Finset.sup_le
    intro D h
    exact (le_timeAt x D.1 _).mp le_rfl a (Finset.mem_filter.mp h).2
  · by_cases h : 0 < (t : ℝ)
    · let D : (vertices x).Vertex := ⟨x.2.1.level t,t,h,rfl⟩
      exact le_trans ((le_timeAt x D.1 t).mpr fun _ ha => ha)
        ((vertices x).le_value (D := D) (u := clock x) (a := a) (show (t : ℝ) ≤ x.1.2 a from le_rfl))
    · exact (show (t : ℝ) ≤ ((vertices x).value (clock x) a : ℝ) from
        le_trans (le_of_not_gt h) ((vertices x).value (clock x) a).2.1)

end Chain
end Bost.DL
