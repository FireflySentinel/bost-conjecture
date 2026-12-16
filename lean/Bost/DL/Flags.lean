import Bost.DL.Proper
import Bost.DL.Topology

/-!
# Simplices of the two-sided bar construction

Use cumulative coordinates on a chain of diagrams. A point of its simplex
is an antitone function to the unit interval with maximum one. For each
arrow we take the largest coordinate of a vertex containing it.
-/
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]


open Classical

abbrev Chain (G : Type*) [Group G] (ι : Type) :=
  {J : Set (Diagram G ι) // J.Finite ∧ ∀ D ∈ J, ∀ E ∈ J, D ≤ E ∨ E ≤ D}

namespace Chain
variable (J : Chain G ι)

abbrev Vertex := ↥J.1
instance : Fintype J.Vertex := J.2.1.fintype

def times : Set (J.Vertex → I) :=
  {u | (∃ D, u D = 1) ∧ ∀ D E : J.Vertex, D.1 ≤ E.1 → u E ≤ u D}

omit [Fintype ι] in
theorem closed_times : IsClosed J.times := by
  have he : J.times = (⋃ D : J.Vertex, {u : J.Vertex → I | u D = 1}) ∩
      ⋂ D : J.Vertex, ⋂ E : J.Vertex, ⋂ (_ : D.1 ≤ E.1), {u : J.Vertex → I | u E ≤ u D} := by
    ext u
    simp [times]
  rw [he]
  exact (isClosed_iUnion_of_finite fun D => isClosed_eq (continuous_apply D) continuous_const).inter
    (isClosed_iInter fun D => isClosed_iInter fun E => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply E) (continuous_apply D))

instance : CompactSpace J.times := isCompact_iff_compactSpace.mp J.closed_times.isCompact

def face : Set (ProperPoint 𝕜 G ι) := ⋂ D : J.Vertex, chart D.1
theorem closed_face : IsClosed (J.face (𝕜 := 𝕜)) := isClosed_iInter fun _ => closed_chart _

def value (u : J.times) (a : Arrow G ι) : I :=
  (Finset.univ.filter fun D : J.Vertex => a ∈ D.1.arrows).sup u.1

omit [Fintype ι] in
theorem continuous_value (a : Arrow G ι) : Continuous fun u => J.value u a :=
  Continuous.finset_sup_apply (f := fun D (u : J.times) => u.1 D)
    (s := Finset.univ.filter fun D : J.Vertex => a ∈ D.1.arrows) fun D _ => (continuous_apply D).comp continuous_subtype_val

omit [Fintype ι] in
theorem le_value {u : J.times} {a : Arrow G ι} {D : J.Vertex} (h : a ∈ D.1.arrows) :
    u.1 D ≤ J.value u a := Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

omit [Fintype ι] in
theorem mem_value {u : J.times} {a : Arrow G ι} {s : ℝ} (hs : 0 < s)
    (h : s ≤ J.value u a) : ∃ D : J.Vertex, a ∈ D.1.arrows ∧ s ≤ u.1 D := by
  let t : I := ⟨s,hs.le,h.trans (J.value u a).2.2⟩
  have ht : ⊥ < t := hs
  obtain ⟨D,hD,hd⟩ := (Finset.le_sup_iff ht).mp (show t ≤ J.value u a from h)
  exact ⟨D,(Finset.mem_filter.mp hD).2,hd⟩

omit [Fintype ι] in
theorem value_flag (u : J.times) : Flag (fun a => J.value u a) where
  nonneg a := (J.value u a).2.1
  le_one a := (J.value u a).2.2
  id i := by
    obtain ⟨D,h⟩ := u.2.1
    have he := J.le_value (u := u) (D := D) (D.1.id i)
    rw [h] at he
    exact he
  inv i g j := by
    change J.value u (i,g,j) ≤ J.value u (j,g⁻¹,i)
    apply Finset.sup_le
    intro D h
    exact J.le_value (D := D) (D.1.inv _ _ _ (Finset.mem_filter.mp h).2)
  comp i g j h k := by
    let t := min ((J.value u (i,g,j) : I) : ℝ) ((J.value u (j,h,k) : I) : ℝ)
    by_cases ht : 0 < t
    · obtain ⟨D,hD,hd⟩ := J.mem_value ht (min_le_left _ _)
      obtain ⟨E,hE,he⟩ := J.mem_value ht (min_le_right _ _)
      rcases J.2.2 D D.2 E E.2 with H|H
      · exact he.trans (J.le_value (D := E) (E.1.comp i g j h k (H hD) hE))
      · exact hd.trans (J.le_value (D := D) (D.1.comp i g j h k hD (H hE)))
    · exact le_trans (le_of_not_gt ht) (J.value _ _).2.1

def assemble (x : (J.face (𝕜 := 𝕜)) × J.times) : ProperBar 𝕜 G ι :=
  ⟨(x.1.1,fun a => J.value x.2 a),J.value_flag x.2,by
    intro a ha
    obtain ⟨D,h⟩ := x.2.2.1
    have he := J.le_value (u := x.2) (D := D) ((Set.mem_iInter.mp x.1.2 D).2 ha)
    rw [h] at he
    exact he, by
    intro a ha
    obtain ⟨D,hd,_⟩ := J.mem_value ha le_rfl
    exact (Set.mem_iInter.mp x.1.2 D).1 hd⟩

theorem continuous_assemble : Continuous (J.assemble (𝕜 := 𝕜)) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).prodMk (continuous_pi fun a =>
    continuous_subtype_val.comp ((J.continuous_value a).comp continuous_snd))

end Chain
end Bost.DL
