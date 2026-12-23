module

public import Bost.Analytic.KasparovPathOperators

@[expose] public section

noncomputable section
open Set ContinuousLinearMap

namespace Bost.Analytic.HilbertModule

variable {J B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [TopologicalSpace J] [CompactSpace J] [T2Space J] [StarOrderedRing C(J, B)] (M : HilbertModule ℂ B)

private def weightedOperator (f : C(J, ℂ)) :
    (M.V →L[ℂ] M.V) →L[ℂ] (C(J, M.V) →L[ℂ] C(J, M.V)) :=
  M.sectionOperator.comp ((weightedConstant f).mkContinuous ‖f‖ fun _ =>
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun t =>
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg _)))

private theorem weightedOperator_rankOne (f : C(J, ℂ)) (x y : M.V) :
    M.weightedOperator f (M.rankOne x y) =
      (M.sectionHilbertModule (J := J)).rankOne (weightedConstant f x) (ContinuousMap.const J y) := by
  apply ContinuousLinearMap.ext
  intro p
  apply ContinuousMap.ext
  intro t
  change f t • M.rankOne x y (p t) = M.right (M.inner y (p t)) (f t • x)
  rw [M.rankOne_apply, map_smul]

private theorem weightedOperator_compact (f : C(J, ℂ)) {T : M.V →L[ℂ] M.V} (h : T ∈ M.compactOperators) :
    M.weightedOperator f T ∈ (M.sectionHilbertModule (J := J)).compactOperators :=
  M.mapsTo_compact (M.sectionHilbertModule (J := J)) (M.weightedOperator f) (fun x y => by
    rw [M.weightedOperator_rankOne]
    exact (M.sectionHilbertModule (J := J)).rankOne_mem_compact _ _) h

private def compactSectionInclusion : C(J, M.compactOperators) →L[ℂ] C(J, M.V →L[ℂ] M.V) := by
  let L : C(J, M.compactOperators) →ₗ[ℂ] C(J, M.V →L[ℂ] M.V) :=
    { toFun F := ⟨fun t => (F t).val, continuous_subtype_val.comp F.continuous⟩
      map_add' _ _ := ContinuousMap.ext fun _ => rfl
      map_smul' _ _ := ContinuousMap.ext fun _ => rfl }
  refine LinearMap.mkContinuous (E := C(J, M.compactOperators)) (F := C(J, M.V →L[ℂ] M.V))
    (σ := RingHom.id ℂ) L 1 (fun F => ?_)
  rw [one_mul]
  exact (ContinuousMap.norm_le (L F) (norm_nonneg F)).mpr F.norm_coe_le_norm

private theorem compactSections_act_compact (F : C(J, M.compactOperators)) :
    M.sectionOperator (M.compactSectionInclusion F) ∈ (M.sectionHilbertModule (J := J)).compactOperators := by
  let L := M.sectionOperator.comp (M.compactSectionInclusion (J := J))
  let D := (M.sectionHilbertModule (J := J)).compactOperators
  let S : Submodule ℂ C(J, M.compactOperators) := D.comap L.toLinearMap
  have hS : IsClosed (S : Set C(J, M.compactOperators)) :=
    (M.sectionHilbertModule (J := J)).isClosed_compactOperators.preimage L.continuous
  let W := Submodule.span ℂ {p : C(J, M.compactOperators) | ∃ (v : M.compactOperators)
      (_ : v ∈ univ) (f : C(J, ℂ)), weightedConstant f v = p}
  have hd : Dense (W : Set C(J, M.compactOperators)) := dense_weightedConstants dense_univ
  have hW : W ≤ S := Submodule.span_le.mpr (by
    rintro _ ⟨v, _, f, rfl⟩
    change M.weightedOperator f v.val ∈ D
    exact M.weightedOperator_compact f v.property)
  change F ∈ S
  exact closure_minimal hW hS (hd F)

theorem sectionOperator_mem_compact (F : C(J, M.V →L[ℂ] M.V))
    (hF : ∀ t, F t ∈ M.compactOperators) :
    M.sectionOperator F ∈ (M.sectionHilbertModule (J := J)).compactOperators := by
  let T : C(J, M.compactOperators) := ⟨fun t => ⟨F t, hF t⟩, F.continuous.subtype_mk _⟩
  have he : M.compactSectionInclusion T = F := ContinuousMap.ext fun _ => rfl
  rw [← he]
  exact M.compactSections_act_compact T

end Bost.Analytic.HilbertModule
