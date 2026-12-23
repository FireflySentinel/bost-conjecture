module

public import Bost.Analytic.GradedKasparovCycle
public import Bost.LocallyCompact.KasparovGroupRestriction

@[expose] public noncomputable section

namespace Bost.Analytic

universe w

variable {G H A B : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ H A} {β : IsometricAction ℂ H B}

def CoefficientGrading.pullbackAs (κ : CoefficientGrading α)
    (q : G →* H) (α' : IsometricAction ℂ G A) (hα : ∀ g a, α' g a = α (q g) a) :
    CoefficientGrading α' where
  grade := κ.grade
  involutive := κ.involutive
  equivariant g a := by
    rw [hα g a,hα g (κ.grade a)]
    exact κ.equivariant (q g) a

def GradedKasparovCycle.pullbackAs {κA : CoefficientGrading α} {κB : CoefficientGrading β}
    (c : GradedKasparovCycle.{w} κA κB) (q : G →* H) (hq : Continuous q)
    (α' : IsometricAction ℂ G A) (hα : ∀ g a, α' g a = α (q g) a)
    (β' : IsometricAction ℂ G B) (hβ : ∀ g b, β' g b = β (q g) b) :
    GradedKasparovCycle.{w} (κA.pullbackAs q α' hα) (κB.pullbackAs q β' hβ) where
  E := c.E.pullbackGroupAs q β' hβ
  countablyGenerated := c.countablyGenerated
  grading := c.grading
  grading_square := c.grading_square
  grading_right := c.grading_right
  grading_inner := c.grading_inner
  grading_equivariant g := c.grading_equivariant (q g)
  representation := c.representation
  representation_star := c.representation_star
  representation_bound := c.representation_bound
  representation_grade := c.representation_grade
  representation_equivariant g a := by
    rw [c.E.pullbackGroupAs_translateMap,hα g a]
    exact c.representation_equivariant (q g) a
  operator := c.operator
  operator_odd := c.operator_odd
  compact_commutator := c.compact_commutator
  compact_square := c.compact_square
  compact_adjoint := c.compact_adjoint
  compact_equivariance g a := by
    change ((c.E.pullbackGroupAs q β' hβ).translateMap g c.operator.val - c.operator.val) *
      c.representation a ∈ c.E.hilbert.compactOperators
    rw [c.E.pullbackGroupAs_translateMap]
    exact c.compact_equivariance (q g) a
  continuous_domain := ⟨fun a => ((c.continuous_domain.continuous_orbit a).comp hq).congr
    (fun g => (hα g a).symm)⟩
  continuous_codomain := ⟨fun b => ((c.continuous_codomain.continuous_orbit b).comp hq).congr
    (fun g => (hβ g b).symm)⟩
  continuous_module := c.continuous_module.pullbackGroupAs q hq β' hβ
  continuous_equivariance_defect a := by
    change Continuous fun g =>
      ((c.E.pullbackGroupAs q β' hβ).translateMap g c.operator.val - c.operator.val) * c.representation a
    exact ((c.continuous_equivariance_defect a).comp hq).congr fun g =>
      congrArg (fun T => (T-c.operator.val)*c.representation a)
        (c.E.pullbackGroupAs_translateMap q β' hβ g c.operator.val).symm

def GradedKasparovCycle.regrade {κA κA' : CoefficientGrading α}
    {κB κB' : CoefficientGrading β} (c : GradedKasparovCycle.{w} κA κB)
    (hA : κA.grade = κA'.grade) (hB : κB.grade = κB'.grade) :
    GradedKasparovCycle.{w} κA' κB' where
  E := c.E
  countablyGenerated := c.countablyGenerated
  grading := c.grading
  grading_square := c.grading_square
  grading_right x b := by rw [← hB]; exact c.grading_right x b
  grading_inner x y := by rw [← hB]; exact c.grading_inner x y
  grading_equivariant := c.grading_equivariant
  representation := c.representation
  representation_star := c.representation_star
  representation_bound := c.representation_bound
  representation_grade a x := by rw [← hA]; exact c.representation_grade a x
  representation_equivariant := c.representation_equivariant
  operator := c.operator
  operator_odd := c.operator_odd
  compact_commutator a := by rw [← hA]; exact c.compact_commutator a
  compact_square := c.compact_square
  compact_adjoint := c.compact_adjoint
  compact_equivariance := c.compact_equivariance
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := c.continuous_module
  continuous_equivariance_defect := c.continuous_equivariance_defect

end Bost.Analytic
