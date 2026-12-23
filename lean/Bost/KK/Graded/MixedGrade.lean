module

public import Bost.KK.Graded.ModuleGrading
public import Bost.Analytic.HilbertModuleMixedCompact

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.Analytic.GradedModuleData

variable {G C : Type*} [Group G] [NonUnitalCStarAlgebra C]
  {γ : IsometricAction ℂ G C} {κ : CoefficientGrading γ}
  {E E' : EquivariantHilbertModule γ}
  (j : GradedModuleData κ E) (j' : GradedModuleData κ E')

def mixedGradeConj : (E.hilbert.V →L[ℂ] E'.hilbert.V) →L[ℂ]
    (E.hilbert.V →L[ℂ] E'.hilbert.V) :=
  (ContinuousLinearMap.compL ℂ E.hilbert.V E'.hilbert.V E'.hilbert.V j'.grading.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℂ E.hilbert.V E.hilbert.V E'.hilbert.V).flip j.grading.toContinuousLinearMap)

theorem mixedGradeConj_apply (S : E.hilbert.V →L[ℂ] E'.hilbert.V) (x : E.hilbert.V) :
    mixedGradeConj j j' S x=j'.grading (S (j.grading x)) := rfl

theorem mixedGradeConj_rankOne (x : E'.hilbert.V) (y : E.hilbert.V) :
    mixedGradeConj j j' (E.hilbert.mixedRankOne E'.hilbert x y) =
      E.hilbert.mixedRankOne E'.hilbert (j'.grading x) (j.grading y) := by
  ext z
  change j'.grading (E'.hilbert.right (E.hilbert.inner y (j.grading z)) x)=
    E'.hilbert.right (E.hilbert.inner (j.grading y) z) (j'.grading x)
  rw [j'.grading_right,← j.grading_inner,j.grading_square]

theorem mixedGradeConj_mem_compact (S : E.hilbert.V →L[ℂ] E'.hilbert.V)
    (hS : S ∈ E.hilbert.mixedCompactOperators E'.hilbert) :
    mixedGradeConj j j' S ∈ E.hilbert.mixedCompactOperators E'.hilbert := by
  let L := mixedGradeConj j j'
  have hle : Submodule.span ℂ (Set.range fun p : E'.hilbert.V × E.hilbert.V =>
      E.hilbert.mixedRankOne E'.hilbert p.1 p.2) ≤
        (E.hilbert.mixedCompactOperators E'.hilbert).comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change mixedGradeConj j j' (E.hilbert.mixedRankOne E'.hilbert x y) ∈ E.hilbert.mixedCompactOperators E'.hilbert
    rw [mixedGradeConj_rankOne]
    exact E.hilbert.mixedRankOne_mem_compact E'.hilbert _ _
  exact closure_minimal hle ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) hS

end Bost.Analytic.GradedModuleData
