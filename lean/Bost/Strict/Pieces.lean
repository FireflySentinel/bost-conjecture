module

public import Bost.Strict.Injective

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc

open DL.Diagram
open Classical

abbrev Index (G : Type*) [Group G] (ι : Type) := DL.Diagram G (Slots ι) × Slots ι

def piece (a : Index G ι) := {y : SingleSpace 𝕜 G ι |
    Spec.dup y.val ∈ DL.chart a.1 ∧ ∀ i, live y.val i → a.1.orb i = a.1.orb a.2}

theorem piece_closed (a : Index G ι) : IsClosed (piece (𝕜 := 𝕜) a) := by
  have hc : Continuous fun y : SingleSpace 𝕜 G ι => y.val.val.2 :=
    continuous_subtype_val.subtype_val.snd
  refine ((DL.closed_chart _).preimage (Spec.cont_dup.comp continuous_subtype_val)).inter ?_
  change IsClosed {y : SingleSpace 𝕜 G ι | ∀ i, live y.val i → a.1.orb i = a.1.orb a.2}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  by_cases h : a.1.orb i = a.1.orb a.2
  · simp [h]
  · simp only [h,imp_false]
    exact ((used_open i).preimage hc).isClosed_compl

theorem piece_locallyFinite : LocallyFinite (piece (𝕜 := 𝕜) (G := G) (ι := ι)) := by
  intro y
  obtain ⟨U,hU,h⟩ := DL.locallyFinite_chart (Spec.dup y.val)
  refine ⟨(fun z : SingleSpace 𝕜 G ι => Spec.dup z.val) ⁻¹' U,
    (Spec.cont_dup.comp continuous_subtype_val).continuousAt hU,
    (h.prod (Set.finite_univ (α := Slots ι))).subset ?_⟩
  rintro ⟨D,i⟩ ⟨z,hz,hu⟩
  exact ⟨⟨Spec.dup z.val,hz.1,hu⟩,trivial⟩

theorem piece_cover [Nonempty ι] :
    (⋃ a : Index G ι, piece (𝕜 := 𝕜) a) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  let D := DL.diagram G y.val.val.1
  have h : Spec.dup y.val ∈ DL.chart D := ⟨Set.Subset.rfl,(Spec.dup y.val).property⟩
  by_cases e : ∃ i, live y.val i
  · obtain ⟨i,hi⟩ := e
    exact Set.mem_iUnion.mpr ⟨(D,i),h,fun j hj => (D.orb_eq j i).mpr (y.property j i hj hi)⟩
  · exact Set.mem_iUnion.mpr ⟨(D,Classical.arbitrary _),h,fun j hj => (e ⟨j,hj⟩).elim⟩

namespace Index
variable (a : Index G ι)
def obj : Orbit G where
  T := (a.1.part (a.1.orb a.2)).Space
  inhabited := ⟨(a.1.part _).marks (a.1.root _)⟩
  trans x y := by
    obtain ⟨g,hg⟩ := a.1.transitive (a.1.orb a.2) y x
    exact ⟨g,hg.symm⟩

def mark (i : Slots ι) : a.obj.T :=
  (a.1.part (a.1.orb a.2)).marks
    (if e : a.1.orb i = a.1.orb a.2 then ⟨i,e⟩ else a.1.root _)

def coeff (y : piece (𝕜 := 𝕜) a) : Idems 𝕜 G a.obj.T ι :=
  ⟨(a.mark,y.val.val.val.2),y.val.val.property.1,by
    intro i j g h
    by_cases e : y.val.val.val.2 i j = base ι _ i j
    · rw [e] at h
      exact ctrl_base a.mark i j g h
    have hi := y.property.2 i ⟨j,Or.inl e⟩
    have hj := y.property.2 j ⟨i,Or.inr e⟩
    simp only [mark,dite_eq_left hi,dite_eq_left hj]
    apply ((a.1.part _).transport _ _ _).mpr
    exact y.property.1.2 (show (i,g,j) ∈ DL.supp (Spec.dup y.val.val).val.2 from Or.inl h)⟩

end Index
end Bost.Strict
