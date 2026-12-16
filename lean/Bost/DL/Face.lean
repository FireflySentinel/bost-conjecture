import Bost.DL.Glue
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]


namespace Chain
open Classical

/-- The largest vertex still active at time t is the t-superlevel diagram. -/
theorem active (p : Pieces 𝕜 G ι) (t : I) (ht : 0 < (t : ℝ)) :
    ∃ D : p.1.Vertex, D.1 = (glue p).2.1.level t ∧ t ≤ p.2.2.1 D := by
  let T := {D : p.1.Vertex | t ≤ p.2.2.1 D}
  have hn : T.Nonempty := by
    obtain ⟨D,hD⟩ := p.2.2.2.1
    exact ⟨D,show t ≤ p.2.2.1 D by rw [hD]; exact t.2.2⟩
  obtain ⟨D,hD,hmax⟩ := (Set.toFinite T).exists_maximalFor (fun E => E.1.arrows) T hn
  refine ⟨D,Diagram.ext (Set.Subset.antisymm ?_ ?_),hD⟩
  · intro a ha
    exact (show t ≤ p.2.2.1 D from hD).trans (p.1.le_value (D := D) ha)
  · intro a ha
    obtain ⟨E,hE,h'⟩ := p.1.mem_value (u := p.2.2) (a := a) ht ha
    rcases p.1.2.2 D D.2 E E.2 with he|he
    · exact hmax h' he hE
    · exact he hE

theorem timeAt_eq (p : Pieces 𝕜 G ι) (D : p.1.Vertex) :
    timeAt (glue p) D.1 = p.2.2.1 D := by
  apply le_antisymm
  · let t := timeAt (glue p) D.1
    by_cases ht : 0 < (t : ℝ)
    · obtain ⟨E,he,hE⟩ := active p t ht
      refine hE.trans (p.2.2.2.2 D E ?_)
      change D.1.arrows ⊆ E.1.arrows
      rw [he]
      exact fun a ha => (le_timeAt (glue p) D.1 t).mp le_rfl a ha
    · exact (show (t : ℝ) ≤ p.2.2.1 D from (le_of_not_gt ht).trans (p.2.2.1 D).2.1)
  · exact (le_timeAt _ _ _).mpr fun a ha => p.1.le_value (D := D) (u := p.2.2) ha

/-- Inserting a vertex of zero barycentric weight either repeats a cumulative
time or appends a zero. Endpoint labels and coefficients restrict along the chain. -/
def Face (p q : Pieces 𝕜 G ι) : Prop :=
  p.2.1.1 = q.2.1.1 ∧
  (∀ D : p.1.Vertex, ∃ E : q.1.Vertex, D.1 = E.1 ∧ p.2.2.1 D = q.2.2.1 E) ∧
  (∀ E : q.1.Vertex, 0 < (q.2.2.1 E : ℝ) →
    ∃ D : p.1.Vertex, E.1 ≤ D.1 ∧ q.2.2.1 E ≤ p.2.2.1 D)

theorem Face.eq {p q : Pieces 𝕜 G ι} (h : Face p q) : glue p = glue q := by
  refine Subtype.ext (Prod.ext h.1 (funext fun a => ?_))
  change (p.1.value p.2.2 a : ℝ) = (q.1.value q.2.2 a : ℝ)
  apply congrArg Subtype.val
  apply le_antisymm
  · apply Finset.sup_le
    intro D hD
    obtain ⟨E,he,hu⟩ := h.2.1 D
    rw [hu]
    exact q.1.le_value (D := E) (he ▸ (Finset.mem_filter.mp hD).2)
  · apply Finset.sup_le
    intro E hE
    by_cases hp : 0 < (q.2.2.1 E : ℝ)
    · obtain ⟨D,he,hu⟩ := h.2.2 E hp
      exact hu.trans (p.1.le_value (D := D) (he (Finset.mem_filter.mp hE).2))
    · exact (show (q.2.2.1 E : ℝ) ≤ (p.1.value p.2.2 a : ℝ) from
        (le_of_not_gt hp).trans (p.1.value p.2.2 a).2.1)

def canonical (x : ProperBar 𝕜 G ι) : Pieces 𝕜 G ι := ⟨vertices x,sectionAt x⟩

theorem canonical_face (p : Pieces 𝕜 G ι) : Face (canonical (glue p)) p := by
  refine ⟨rfl,?_,?_⟩
  · rintro ⟨_,t,ht,rfl⟩
    obtain ⟨D,hd,_⟩ := active p t ht
    exact ⟨D,hd.symm,(congrArg (timeAt (glue p)) hd.symm).trans (timeAt_eq p D)⟩
  · intro E ht
    let t := p.2.2.1 E
    let D := (glue p).2.1.level t
    refine ⟨⟨D,t,ht,rfl⟩,?_,(le_timeAt (glue p) D t).mpr (fun _ h => h)⟩
    exact fun _ ha => p.1.le_value (D := E) (u := p.2.2) ha

abbrev SimplicialBar (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] :=
  Quot (Face (𝕜 := 𝕜) (G := G) (ι := ι))

def simplicialHomeo : SimplicialBar 𝕜 G ι ≃ₜ ProperBar 𝕜 G ι where
  toFun := Quot.lift glue (fun _ _ h => h.eq)
  invFun x := Quot.mk _ (canonical x)
  left_inv x := by
    induction x using Quot.inductionOn with
    | _ p => exact Quot.sound (canonical_face p)
  right_inv := assemble_sectionAt
  continuous_toFun := continuous_quot_lift _ quotient_glue.continuous
  continuous_invFun := by
    apply quotient_glue.continuous_iff.mpr
    exact continuous_quot_mk.congr fun p => (Quot.sound (canonical_face p)).symm

end Chain
end Bost.DL
