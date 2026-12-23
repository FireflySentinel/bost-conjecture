module

public import Bost.KK.Graded.ProductExistence

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.MeyerNest

open Analytic KK.Uniqueness

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κ : CoefficientGrading β}

variable (x : GradedKasparovCycle (CoefficientGrading.trivial α) κ)
  (y : GradedKasparovCycle κ (CoefficientGrading.trivial γ))

structure RightGradingMultiplier where
  map : x.E.hilbert.V →ₗᵢ[ℂ] x.E.hilbert.V
  square : Function.Involutive map
  right (b : B) (e : x.E.hilbert.V) :
    map (x.E.hilbert.right b e) = x.E.hilbert.right (κ.grade b) (map e)
  inner (e f : x.E.hilbert.V) :
    x.E.hilbert.inner (map e) (map f) = κ.grade (x.E.hilbert.inner e f)
  equivariant (g : G) (e : x.E.hilbert.V) : map (x.E.act g e) = x.E.act g (map e)
  grading (e : x.E.hilbert.V) : map (x.grading e) = x.grading (map e)
  representation (a : A) (e : x.E.hilbert.V) : map (x.representation a e) = x.representation a (map e)
  operator (e : x.E.hilbert.V) : map (x.operator.val e) = x.operator.val (map e)

structure LeftGradingInvolution where
  map : y.E.hilbert.V →ₗᵢ[ℂ] y.E.hilbert.V
  square : Function.Involutive map
  inner (e f : y.E.hilbert.V) : y.E.hilbert.inner (map e) (map f) = y.E.hilbert.inner e f
  equivariant (g : G) (e : y.E.hilbert.V) : map (y.E.act g e) = y.E.act g (map e)
  grading (e : y.E.hilbert.V) : map (y.grading e) = y.grading (map e)
  representation (b : B) (e : y.E.hilbert.V) : map (y.representation b e) = y.representation (κ.grade b) (map e)

structure LeftGradingMultiplier extends LeftGradingInvolution y where
  operator (e : y.E.hilbert.V) : map (y.operator.val e) = y.operator.val (map e)

namespace RightGradingMultiplier

variable {x} (R : RightGradingMultiplier x)

def ungraded : GradedKasparovCycle (CoefficientGrading.trivial α) (CoefficientGrading.trivial β) where
  E := x.E
  countablyGenerated := x.countablyGenerated
  grading := R.map.comp x.grading
  grading_square e := by
    change R.map (x.grading (R.map (x.grading e))) = e
    rw [← R.grading, R.square, x.grading_square]
  grading_right e b := by
    change R.map (x.grading (x.E.hilbert.right b e)) = x.E.hilbert.right b (R.map (x.grading e))
    rw [x.grading_right, R.right, κ.involutive]
  grading_inner e f := by
    change x.E.hilbert.inner (R.map (x.grading e)) (R.map (x.grading f)) = x.E.hilbert.inner e f
    rw [R.inner, x.grading_inner, κ.involutive]
  grading_equivariant g e := by
    change R.map (x.grading (x.E.act g e)) = x.E.act g (R.map (x.grading e))
    rw [x.grading_equivariant, R.equivariant]
  representation := x.representation
  representation_star := x.representation_star
  representation_bound := x.representation_bound
  representation_grade a e := by
    change R.map (x.grading (x.representation a e)) = x.representation a (R.map (x.grading e))
    rw [x.representation_grade]
    exact R.representation a (x.grading e)
  representation_equivariant := x.representation_equivariant
  operator := x.operator
  operator_odd e := by
    change R.map (x.grading (x.operator.val e)) = -x.operator.val (R.map (x.grading e))
    rw [x.operator_odd,map_neg,R.operator]
  compact_commutator := x.compact_commutator
  compact_square := x.compact_square
  compact_adjoint := x.compact_adjoint
  compact_equivariance := x.compact_equivariance
  continuous_domain := x.continuous_domain
  continuous_codomain := x.continuous_codomain
  continuous_module := x.continuous_module
  continuous_equivariance_defect := x.continuous_equivariance_defect

end RightGradingMultiplier

namespace LeftGradingInvolution

variable {y} (U : LeftGradingInvolution y)

local notation "N" => y.E.hilbert

theorem isAdjoint : (N).IsAdjoint U.map.toContinuousLinearMap U.map.toContinuousLinearMap := by
  intro e f
  change (N).inner (U.map e) f = (N).inner e (U.map f)
  have h := U.inner e (U.map f)
  rwa [U.square f] at h

def adjointable : (N).adjointable :=
  ⟨U.map.toContinuousLinearMap,U.map.toContinuousLinearMap,U.isAdjoint⟩

theorem adjointable_star : star U.adjointable = U.adjointable :=
  Subtype.ext (((N).isAdjoint_star U.adjointable).unique U.isAdjoint)

end LeftGradingInvolution

namespace LeftGradingMultiplier

variable {y} (U : LeftGradingMultiplier y)

local notation "N" => y.E.hilbert

abbrev adjointable : (N).adjointable := U.toLeftGradingInvolution.adjointable

theorem adjointable_star : star U.adjointable = U.adjointable :=
  U.toLeftGradingInvolution.adjointable_star

theorem adjointable_commute : Commute U.adjointable y.operator :=
  Subtype.ext (ContinuousLinearMap.ext U.operator)

local notation "J" => U.adjointable.val
local notation "F" => y.operator.val

theorem twist_representation (b : B) : J * y.representation b = y.representation (κ.grade b) * J :=
  ContinuousLinearMap.ext (U.representation b)

theorem operator_square : (J*F)*(J*F) = F*F := by
  have h : F*J = J*F := congrArg Subtype.val (U.adjointable_commute.eq.symm)
  have h₁ : J*J = 1 := ContinuousLinearMap.ext U.square
  rw [show (J*F)*(J*F) = J*(F*J)*F by noncomm_ring, h, ← mul_assoc, h₁, one_mul]

theorem translate_twist (g : G) : y.E.translateMap g (J*F) = J * y.E.translateMap g F := by
  apply ContinuousLinearMap.ext
  intro e
  simp only [mul_apply_eq_comp, y.E.translateMap_apply]
  exact (U.equivariant g _).symm

theorem defect (g : G) (b : B) :
    (y.E.translateMap g (J*F) - J*F) * y.representation b =
      J * ((y.E.translateMap g F - F) * y.representation b) := by
  rw [U.translate_twist]
  noncomm_ring

def ungraded : GradedKasparovCycle (CoefficientGrading.trivial β) (CoefficientGrading.trivial γ) where
  E := y.E
  countablyGenerated := y.countablyGenerated
  grading := U.map.comp y.grading
  grading_square e := by
    change U.map (y.grading (U.map (y.grading e))) = e
    rw [← U.grading, U.square, y.grading_square]
  grading_right e c := by
    change U.map (y.grading ((N).right c e)) = (N).right c (U.map (y.grading e))
    rw [y.grading_right]
    exact ((N).isAdjoint_star U.adjointable).rightLinear _ _
  grading_inner e f := by
    change (N).inner (U.map (y.grading e)) (U.map (y.grading f)) = (N).inner e f
    rw [U.inner]
    exact y.grading_inner _ _
  grading_equivariant g e := by
    change U.map (y.grading (y.E.act g e)) = y.E.act g (U.map (y.grading e))
    rw [y.grading_equivariant, U.equivariant]
  representation := y.representation
  representation_star := y.representation_star
  representation_bound := y.representation_bound
  representation_grade b e := by
    change U.map (y.grading (y.representation b e)) = y.representation b (U.map (y.grading e))
    rw [y.representation_grade, U.representation, κ.involutive]
  representation_equivariant := y.representation_equivariant
  operator := U.adjointable * y.operator
  operator_odd e := by
    change U.map (y.grading (U.map (y.operator.val e))) = -U.map (y.operator.val (U.map (y.grading e)))
    rw [← U.grading, U.square, y.operator_odd, ← U.operator, U.square]
  compact_commutator b := by
    change ((J*F)*y.representation b - y.representation b*(J*F)) ∈ (N).compactOperators
    have h := U.twist_representation (κ.grade b)
    rw [κ.involutive] at h
    rw [← mul_assoc (y.representation b), ← h]
    rw [show (J*F)*y.representation b - (J*y.representation (κ.grade b))*F =
      J*(F*y.representation b-y.representation (κ.grade b)*F) by noncomm_ring]
    exact (N).adjointable_mul_mem_compact U.adjointable (y.compact_commutator b)
  compact_square b := by
    change (((J*F)*(J*F)-1)*y.representation b) ∈ (N).compactOperators
    rw [U.operator_square]
    exact y.compact_square b
  compact_adjoint b := by
    have hs : star (U.adjointable * y.operator) = U.adjointable * star y.operator := by
      rw [star_mul,U.adjointable_star]
      have h := congrArg star U.adjointable_commute.eq
      simpa only [star_mul,U.adjointable_star] using h
    rw [hs]
    change ((J*F-J*(star y.operator).val)*y.representation b) ∈ (N).compactOperators
    rw [show (J*F-J*(star y.operator).val)*y.representation b =
      J*((F-(star y.operator).val)*y.representation b) by noncomm_ring]
    exact (N).adjointable_mul_mem_compact U.adjointable (y.compact_adjoint b)
  compact_equivariance g b := by
    change (y.E.translateMap g (J*F) - J*F) * y.representation b ∈ (N).compactOperators
    rw [U.defect]
    exact (N).adjointable_mul_mem_compact U.adjointable (y.compact_equivariance g b)
  continuous_domain := y.continuous_domain
  continuous_codomain := y.continuous_codomain
  continuous_module := y.continuous_module
  continuous_equivariance_defect b := by
    change Continuous (fun g => (y.E.translateMap g (J*F) - J*F) * y.representation b)
    simp only [U.defect]
    exact continuous_const.mul (y.continuous_equivariance_defect b)

theorem ungraded_selfAdjoint (h : star y.operator = y.operator) :
    star U.ungraded.operator = U.ungraded.operator := by
  change star (U.adjointable * y.operator) = U.adjointable * y.operator
  rw [star_mul, U.adjointable_star,h,U.adjointable_commute.eq]

end LeftGradingMultiplier

theorem ungradedProductWith (R : RightGradingMultiplier x) (U : LeftGradingMultiplier y)
    (z : ContinuousKasparovCycle α γ)
    (T : x.E.hilbert.V →L[ℂ] (y.E.hilbert.V →L[ℂ] z.E.hilbert.V))
    (hT : ∀ e f, T (R.map e) f = T e (U.map f))
    (h : GradedProductWith κ x y z T) :
    ProductWith R.ungraded.toContinuousKasparovCycle.toKasparovCycle
      U.ungraded.toContinuousKasparovCycle.toKasparovCycle z.toKasparovCycle T := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  refine ⟨h₁,h₂,h₃,?_,h₅,?_,h₇⟩
  · intro (e : x.E.hilbert.V) (f : y.E.hilbert.V)
    change z.grading.val (T e f) = T (R.map (x.grading e)) (U.map (y.grading f))
    rw [hT,U.square]
    exact h₄ e f
  · intro (e : x.E.hilbert.V)
    have hleft : (T e).comp (U.adjointable.val * y.operator.val) = (T (R.map e)).comp y.operator.val := by
      apply ContinuousLinearMap.ext
      intro f
      exact (hT e (y.operator.val f)).symm
    change (T e).comp (U.adjointable.val * y.operator.val) -
      z.operator.val.comp (T (R.map (x.grading e))) ∈ y.E.hilbert.mixedCompactOperators z.E.hilbert
    rw [hleft]
    rw [R.grading]
    exact h₆ (R.map e)

end Bost.MeyerNest
