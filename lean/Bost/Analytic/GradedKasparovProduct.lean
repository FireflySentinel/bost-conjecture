module

public import Bost.Analytic.GradedKasparovCycle
public import Bost.KK.Relations

@[expose] public noncomputable section

namespace Bost.Analytic

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    (κ : CoefficientGrading β)

def GradedProductWith
    (x : GradedKasparovCycle (CoefficientGrading.trivial α) κ)
    (y : GradedKasparovCycle κ (CoefficientGrading.trivial γ))
    (z : ContinuousKasparovCycle α γ)
    (T : x.E.hilbert.V →L[ℂ] (y.E.hilbert.V →L[ℂ] z.E.hilbert.V)) : Prop :=
  (∀ a a' b b', z.E.hilbert.inner (T a b) (T a' b') =
    y.E.hilbert.inner b (y.representation (x.E.hilbert.inner a a') b')) ∧
  Dense (Submodule.span ℂ (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V => T p.1 p.2) :
    Set z.E.hilbert.V) ∧
  (∀ a e η, z.representation a (T e η) = T (x.representation a e) η) ∧
  (∀ e η, z.grading.val (T e η) = T (x.grading e) (y.grading η)) ∧
  (∀ g e η, z.E.act g (T e η) = T (x.E.act g e) (y.E.act g η)) ∧
  (∀ e, (T e).comp y.operator.val - z.operator.val.comp (T (x.grading e)) ∈
    y.E.hilbert.mixedCompactOperators z.E.hilbert) ∧
  ∃ P : z.E.hilbert.adjointable, (∀ e η, P.val (T e η) = T (x.operator.val e) η) ∧
    ∀ a, ∃ k ∈ z.E.hilbert.compactOperators,
      KasparovCycle.IsPositiveOperator (M := z.E.hilbert)
        (z.representation a * (P.val * z.operator.val + z.operator.val * P.val) *
          z.representation (star a) + k)

def GradedCycleProductWith {κA : CoefficientGrading α} {κC : CoefficientGrading γ}
    (x : GradedKasparovCycle κA κ)
    (y : GradedKasparovCycle κ κC)
    (z : GradedKasparovCycle κA κC)
    (T : x.E.hilbert.V →L[ℂ] (y.E.hilbert.V →L[ℂ] z.E.hilbert.V)) : Prop :=
  (∀ a a' b b', z.E.hilbert.inner (T a b) (T a' b') =
    y.E.hilbert.inner b (y.representation (x.E.hilbert.inner a a') b')) ∧
  Dense (Submodule.span ℂ (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V => T p.1 p.2) :
    Set z.E.hilbert.V) ∧
  (∀ a e η, z.representation a (T e η) = T (x.representation a e) η) ∧
  (∀ e η, z.grading (T e η) = T (x.grading e) (y.grading η)) ∧
  (∀ g e η, z.E.act g (T e η) = T (x.E.act g e) (y.E.act g η)) ∧
  (∀ e, (T e).comp y.operator.val - z.operator.val.comp (T (x.grading e)) ∈
    y.E.hilbert.mixedCompactOperators z.E.hilbert) ∧
  ∃ P : z.E.hilbert.adjointable, (∀ e η, P.val (T e η) = T (x.operator.val e) η) ∧
    ∀ a, ∃ k ∈ z.E.hilbert.compactOperators,
      KasparovCycle.IsPositiveOperator (M := z.E.hilbert)
        (z.representation a * (P.val * z.operator.val + z.operator.val * P.val) *
          z.representation (star a) + k)

end Bost.Analytic
