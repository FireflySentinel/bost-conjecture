module

public import Bost.LocallyCompact.KasparovCycle
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public noncomputable section

namespace Bost.Analytic

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

structure CoefficientGrading (α : IsometricAction ℂ G A) where
  grade : A →⋆ₙₐ[ℂ] A
  involutive : Function.Involutive grade
  equivariant (g : G) (a : A) : grade (α g a) = α g (grade a)

def CoefficientGrading.trivial (α : IsometricAction ℂ G A) : CoefficientGrading α where
  grade := NonUnitalStarAlgHom.id ℂ A
  involutive _ := rfl
  equivariant _ _ := rfl

universe w

structure GradedKasparovCycle {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    (κ : CoefficientGrading α) (κB : CoefficientGrading β) where
  E : EquivariantHilbertModule.{w} β
  countablyGenerated : E.hilbert.CountablyGenerated
  grading : E.hilbert.V →ₗᵢ[ℂ] E.hilbert.V
  grading_square (x : E.hilbert.V) : grading (grading x) = x
  grading_right (x : E.hilbert.V) (b : B) :
    grading (E.hilbert.right b x) = E.hilbert.right (κB.grade b) (grading x)
  grading_inner (x y : E.hilbert.V) : E.hilbert.inner (grading x) (grading y) = κB.grade (E.hilbert.inner x y)
  grading_equivariant (g : G) (x : E.hilbert.V) : grading (E.act g x) = E.act g (grading x)
  representation : A →ₙₐ[ℂ] (E.hilbert.V →L[ℂ] E.hilbert.V)
  representation_star (a : A) : E.hilbert.IsAdjoint (representation a) (representation (star a))
  representation_bound (a : A) : ‖representation a‖ ≤ ‖a‖
  representation_grade (a : A) (x : E.hilbert.V) :
    grading (representation a x) = representation (κ.grade a) (grading x)
  representation_equivariant (g : G) (a : A) : E.translateMap g (representation a) = representation (α g a)
  operator : E.hilbert.adjointable
  operator_odd (x : E.hilbert.V) : grading (operator.val x) = -operator.val (grading x)
  compact_commutator (a : A) :
    (operator.val * representation a - representation (κ.grade a) * operator.val) ∈ E.hilbert.compactOperators
  compact_square (a : A) :
    ((operator.val * operator.val - 1) * representation a) ∈ E.hilbert.compactOperators
  compact_adjoint (a : A) :
    ((operator.val - (star operator).val) * representation a) ∈ E.hilbert.compactOperators
  compact_equivariance (g : G) (a : A) :
    ((E.translateMap g operator.val - operator.val) * representation a) ∈ E.hilbert.compactOperators
  continuous_domain : α.StronglyContinuous
  continuous_codomain : β.StronglyContinuous
  continuous_module : E.StronglyContinuous
  continuous_equivariance_defect (a : A) :
    Continuous fun g : G => (E.translateMap g operator.val - operator.val) * representation a

end Bost.Analytic
