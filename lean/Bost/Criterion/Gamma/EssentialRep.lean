module

public import OAI.Analysis.WeakInfiniteness.TensorFoundations
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public noncomputable section

open Filter Topology ContinuousLinearMap
open scoped CStarAlgebra

namespace Bost.Criterion.Gamma

open OAI.WeakPureInfiniteness

universe u

variable {D : Type*} [NonUnitalCStarAlgebra D] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : D →⋆ₙₐ[ℂ] (H →L[ℂ] H))

def essentialSpace : Submodule ℂ H :=
  (Submodule.span ℂ {x | ∃ d h, ρ d h = x}).topologicalClosure

instance essentialSpace_complete : CompleteSpace (essentialSpace ρ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem mem_essentialSpace (d : D) (h : H) : ρ d h ∈ essentialSpace ρ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨d, h, rfl⟩)

def essentialOperator (d : D) : essentialSpace ρ →L[ℂ] essentialSpace ρ :=
  ((ρ d).comp (essentialSpace ρ).subtypeL).codRestrict (essentialSpace ρ)
    fun x => mem_essentialSpace ρ d x.val

theorem essentialOperator_val (d : D) (x : essentialSpace ρ) :
    (essentialOperator ρ d x).val = ρ d x.val := rfl

def essentialRep : D →⋆ₙₐ[ℂ] (essentialSpace ρ →L[ℂ] essentialSpace ρ) where
  toFun := essentialOperator ρ
  map_zero' := ContinuousLinearMap.ext fun x => Subtype.ext (by
    rw [essentialOperator_val, map_zero]
    rfl)
  map_add' a b := ContinuousLinearMap.ext fun x => Subtype.ext (by
    rw [essentialOperator_val, map_add]
    rfl)
  map_smul' c a := ContinuousLinearMap.ext fun x => Subtype.ext (by
    rw [essentialOperator_val, map_smul]
    rfl)
  map_mul' a b := ContinuousLinearMap.ext fun x => Subtype.ext (by
    rw [essentialOperator_val, map_mul]
    rfl)
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (eq_adjoint_iff _ _).mpr fun x y => ?_
    change inner ℂ (ρ (star a) x.val) y.val = inner ℂ x.val (ρ a y.val)
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left]

theorem essentialRep_val (d : D) (x : essentialSpace ρ) :
    (essentialRep ρ d x).val = ρ d x.val := rfl

theorem essentialRep_injective (hρ : Function.Injective ρ) : Function.Injective (essentialRep ρ) := by
  refine (injective_iff_map_eq_zero (essentialRep ρ)).mpr fun d hd => ?_
  have h : ρ (d * star d) = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h' := congrArg Subtype.val (DFunLike.congr_fun hd
      ⟨ρ (star d) x, mem_essentialSpace ρ (star d) x⟩)
    rw [essentialRep_val] at h'
    rw [map_mul]
    exact h'
  have h0 : d * star d = 0 := hρ (h.trans (map_zero ρ).symm)
  exact mul_star_self_eq_zero.mp h0

theorem essentialRep_dense :
    Dense (Submodule.span ℂ {x | ∃ d h, essentialRep ρ d h = x} : Set (essentialSpace ρ)) := by
  let T : Submodule ℂ H := (Submodule.span ℂ {x | ∃ d h, essentialRep ρ d h = x}).map
    (essentialSpace ρ).subtype
  have hgen : {x | ∃ d h, ρ d h = x} ⊆ (T.topologicalClosure : Set H) := by
    rintro _ ⟨d, h, rfl⟩
    let := CStarAlgebra.spectralOrder D
    let := CStarAlgebra.spectralOrderedRing D
    have hu := (CStarAlgebra.increasingApproximateUnit D).tendsto_mul_right d
    have hc : Continuous fun a : D => ρ a h :=
      (ContinuousLinearMap.apply ℂ H h).continuous.comp
        (AddMonoidHomClass.continuous_of_bound ρ 1 fun a =>
          (NonUnitalStarAlgHom.norm_apply_le ρ a).trans_eq (one_mul _).symm)
    have ht := (hc.tendsto d).comp hu
    have := (CStarAlgebra.increasingApproximateUnit D).neBot
    refine mem_closure_of_tendsto ht (Eventually.of_forall fun e => ?_)
    refine ⟨⟨ρ (e * d) h, mem_essentialSpace ρ _ _⟩, Submodule.subset_span
      ⟨e, ⟨ρ d h, mem_essentialSpace ρ d h⟩, Subtype.ext ?_⟩, rfl⟩
    rw [essentialRep_val]
    change ρ e (ρ d h) = ρ (e * d) h
    rw [map_mul]
    rfl
  intro x
  have hx : x.val ∈ T.topologicalClosure := by
    have h : essentialSpace ρ ≤ T.topologicalClosure :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen)
        T.isClosed_topologicalClosure
    exact h x.property
  rw [closure_subtype]
  exact hx

end Bost.Criterion.Gamma
