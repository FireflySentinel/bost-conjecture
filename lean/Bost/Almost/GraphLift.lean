module

public import Bost.Almost.GraphFiniteRank

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Analytic.BanachPair ContinuousLinearMap

namespace Bost.Lafforgue

section Lift

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup Z] [Module ℂ Z]
    (e : X →ₗ[ℂ] Z) (he : Function.Injective e)
    (f : X →ₗ[ℂ] Z) (M : ℝ) (hM : ∀ x, ∃ y : X, e y = f x ∧ ‖y‖ ≤ M * ‖x‖)

def graphApproxLift : X →L[ℂ] X := by
  let g (x : X) := Classical.choose (hM x)
  have hg (x : X) : e (g x) = f x := (Classical.choose_spec (hM x)).1
  let gL : X →ₗ[ℂ] X :=
    { toFun := g
      map_add' := fun x y => he (by rw [hg,map_add f,map_add e,hg,hg])
      map_smul' := fun c x => he (by rw [hg,map_smul f,map_smul e,hg]; rfl) }
  exact gL.mkContinuous M fun x => (Classical.choose_spec (hM x)).2

theorem graphApproxLift_eq (x : X) : e (graphApproxLift e he f M hM x) = f x := (Classical.choose_spec (hM x)).1

theorem graphApproxLift_norm (hM0 : 0 ≤ M) : ‖graphApproxLift e he f M hM‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM0 fun x => (Classical.choose_spec (hM x)).2

end Lift

section Rank

variable {X Z : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Z] [Module ℂ Z]
  (e : X →ₗ[ℂ] Z) (he : Function.Injective e)

include he in
theorem finiteRange_of_image_span {ι : Type*} [Finite ι] (v : ι → Z) (T : X →ₗ[ℂ] X)
    (h : ∀ x, e (T x) ∈ Submodule.span ℂ (Set.range v)) : FiniteDimensional ℂ T.range := by
  let W := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let F : T.range →ₗ[ℂ] W := (e.comp T.range.subtype).codRestrict W (fun x => by
    obtain ⟨u,hu⟩ := x.property
    change e x.val ∈ W
    rw [← hu]
    exact h u)
  exact FiniteDimensional.of_injective F (fun x y hxy => Subtype.ext (he (congrArg Subtype.val hxy)))

end Rank

end Bost.Lafforgue

namespace Bost.Lafforgue

section Paired

open Bost.Analytic Bost.Analytic.BanachPair

variable (E : BanachPair ℂ ℂ)
  (hL : ∀ a x, E.left a x = a • x) (hR : ∀ a x, E.right a x = a • x)
  (hsepR : ∀ x : E.Right, (∀ y : E.Left, E.pairing y x = 0) → x = 0)
  (hsepL : ∀ y : E.Left, (∀ x : E.Right, E.pairing y x = 0) → y = 0)
  {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (eR : E.Right →ₗ[ℂ] X) (heR : Function.Injective eR) (eL : E.Left →ₗ[ℂ] Y) (heL : Function.Injective eL)
  (P : Y →ₗ[ℂ] X →ₗ[ℂ] ℂ) (hP : ∀ y x, E.pairing y x = P (eL y) (eR x))

include hL hR hsepR hsepL heL heR hP in
theorem pairedResidualApprox (T : E.Operator) (_hT : E.IsModuleOperator T)
    (A : X →ₗ[ℂ] X) (B : Y →ₗ[ℂ] Y) (hAB : ∀ y x, P (B y) x = P y (A x))
    {ι : Type*} [Finite ι] (v : ι → X) (hv : ∀ x, A x ∈ Submodule.span ℂ (Set.range v))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : ∀ x : E.Right, ∃ z : E.Right, eR z = eR (T.2 x) - A (eR x) ∧ ‖z‖ ≤ δ * ‖x‖)
    (hy : ∀ y : E.Left, ∃ z : E.Left, eL z = eL (T.1 y) - B (eL y) ∧ ‖z‖ ≤ δ * ‖y‖) :
    ∃ K ∈ E.compactOperators, ‖T-K‖ ≤ δ ∧
      (∀ x : E.Right, eR (K.2 x) = A (eR x)) ∧ (∀ y : E.Left, eL (K.1 y) = B (eL y)) := by
  let fR := eR.comp T.2.toLinearMap - A.comp eR
  let fL := eL.comp T.1.toLinearMap - B.comp eL
  let U : E.Operator := (graphApproxLift eL heL fL δ hy,graphApproxLift eR heR fR δ hx)
  let K := T-U
  have hkR (x : E.Right) : eR (K.2 x) = A (eR x) := by
    change eR (T.2 x-U.2 x) = _
    rw [map_sub,graphApproxLift_eq]
    change eR (T.2 x)-(eR (T.2 x)-A (eR x)) = _
    abel
  have hkL (y : E.Left) : eL (K.1 y) = B (eL y) := by
    change eL (T.1 y-U.1 y) = _
    rw [map_sub,graphApproxLift_eq]
    change eL (T.1 y)-(eL (T.1 y)-B (eL y)) = _
    abel
  have hmod : E.IsModuleOperator K := by
    constructor
    · intro a y
      rw [hL,hL,map_smul]
    · intro a x
      rw [hR,hR,map_smul]
    · intro y x
      rw [hP,hP,hkR,hkL,hAB]
  let : FiniteDimensional ℂ K.2.toLinearMap.range := finiteRange_of_image_span eR heR v K.2.toLinearMap
    fun x => by change eR (K.2 x) ∈ _; rw [hkR x]; exact hv (eR x)
  have hK := finiteRank_pair_compact E hR hsepR hsepL K hmod
  refine ⟨K,hK,?_,hkR,hkL⟩
  have h : T-K = U := sub_sub_cancel _ _
  rw [h]
  exact max_le (graphApproxLift_norm eL heL fL δ hy hδ) (graphApproxLift_norm eR heR fR δ hx hδ)

end Paired

end Bost.Lafforgue
