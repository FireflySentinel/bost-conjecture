module

public import Bost.LocallyCompact.HaarPathCoefficientEvaluation
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

noncomputable section
open scoped unitInterval CStarAlgebra

namespace Bost.Analytic

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem pathCoefficientsPointwiseStarOrdered : StarOrderedRing C(I,B) where
  le_iff x y := by
    constructor
    · intro h
      let a : C(I,B) := y-x
      have ha (t : I) : 0 ≤ a t := sub_nonneg.mpr (h t)
      have hs : IsSelfAdjoint a :=
        show star a=a from ContinuousMap.ext fun t => (IsSelfAdjoint.of_nonneg (ha t)).star_eq
      let p := cfcₙ Real.sqrt a
      have hp (t : I) : p t=CFC.sqrt (a t) := by
        rw [CFC.sqrt_eq_real_sqrt _ (ha t)]
        let ev : C(I,B) →⋆ₙₐ[ℝ] B := sectionEvaluationStarHom (𝕜 := ℝ) t
        exact ev.map_cfcₙ Real.sqrt a (hf := Real.continuous_sqrt.continuousOn)
          (hf₀ := Real.sqrt_zero) (hφ := continuous_eval_const _) (ha := hs)
          (hφa := IsSelfAdjoint.of_nonneg (ha t))
      refine ⟨star p*p,AddSubmonoid.subset_closure ⟨p,rfl⟩,ContinuousMap.ext fun t => ?_⟩
      change y t=x t+star (p t)*p t
      rw [hp,(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (a t))).star_eq,CFC.sqrt_mul_sqrt_self _ (ha t)]
      change y t=x t+(y t-x t)
      abel
    · rintro ⟨p,hp,rfl⟩ t
      let S : AddSubmonoid C(I,B) :=
        { carrier := {q | 0 ≤ q t}
          zero_mem' := le_rfl
          add_mem' := fun hx hy => add_nonneg hx hy }
      have hS : Set.range (fun q : C(I,B) => star q*q) ⊆ S := by
        rintro _ ⟨q,rfl⟩
        exact star_mul_self_nonneg (q t)
      exact le_add_of_nonneg_right (show 0 ≤ p t from (AddSubmonoid.closure_le.mpr hS) hp)

end Bost.Analytic
