import Bost.Proper.Cover

/-! # The final topology of the simplices in the barycentric subdivision -/
noncomputable section
open scoped Classical
namespace Bost.Proper
variable {G : Type*}

open Topology

namespace Flag
variable [Group G]

/-- The disjoint union of the simplices. -/
abbrev Pieces (G : Type*) := Σ S : Flag G, S.Points

def barycenter (u : Pieces G) : Simplex G := u.1.point u.2

theorem surj : Function.Surjective (barycenter (G:=G)) := by
  intro x
  obtain ⟨S,z,h,-⟩ := cover x
  exact ⟨⟨S,z⟩,h⟩

theorem cont_barycenter : Continuous (barycenter (G:=G)) :=
  continuous_sigma fun S => S.cont_point

def inFace (F : Finset G) := {S : Flag G | S.sets ⊆ F.powerset}

omit [Group G] in
theorem finite_inFace (F : Finset G) : (inFace F).Finite := by
  have e : inFace F = sets ⁻¹' (F.powerset.powerset : Set (Finset (Finset G))) := by
    ext S
    exact Finset.mem_powerset.symm
  rw [e]
  apply Set.Finite.preimage _ F.powerset.powerset.finite_toSet
  exact (show Function.Injective (sets (G:=G)) from fun _ _ h => ext h).injOn

theorem closed_face (U : Set (Simplex G)) (hu : ∀ S : Flag G, IsClosed (S.point ⁻¹' U))
    (F : Finset G) : IsClosed ((fun z : Face F => (⟨z.val⟩ : Simplex G)) ⁻¹' U) := by
  let b := fun z : Face F => (⟨z.val⟩ : Simplex G)
  let V := ⋃ S ∈ inFace F, S.point '' (S.point ⁻¹' U)
  have hv : IsClosed V := (finite_inFace F).isClosed_biUnion fun S _ =>
    ((hu S).isCompact.image S.cont_point).isClosed
  have he : b ⁻¹' U = b ⁻¹' V := by
    ext z
    constructor
    · intro h
      obtain ⟨S,w,hz,_,hs⟩ := cover (b z)
      have hS : S ∈ inFace F := fun A ha =>
        Finset.mem_powerset.mpr fun g hg => z.property (hs A ha hg)
      exact Set.mem_iUnion₂.mpr ⟨S,hS,w,show S.point w ∈ U by rw [hz]; exact h,hz⟩
    · intro h
      obtain ⟨S,_,w,hw,e⟩ := Set.mem_iUnion₂.mp (show b z ∈ V from h)
      exact (show b z ∈ U by rw [← e]; exact hw)
  change IsClosed (b ⁻¹' U)
  rw [he]
  exact hv.preimage (through_face continuous_subtype_val F (fun x : Face F => x.property))

theorem quotient : IsQuotientMap (barycenter (G:=G)) := by
  refine isQuotientMap_iff_isClosed.mpr ⟨surj,fun U => ⟨fun h => h.preimage cont_barycenter,?_⟩⟩
  intro h
  apply ((isQuotientMap_iff_isClosed.mp realizes).2 U).mpr
  exact isClosed_sigma_iff.mpr (closed_face U (isClosed_sigma_iff.mp h))

end Flag
end Bost.Proper
