module

public import Bost.Almost.GraphGrading
public import Bost.Almost.GraphOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem unfrm_grade (f : V → Lam V) : C.unfrm (fun x => lamGrading V (f x)) = (C.unfrm f).grade := by
  funext k x
  by_cases hk : k < Module.finrank ℝ V + 1
  · rw [TForm.grade_apply, C.unfrm_apply_of_lt _ hk, C.unfrm_apply_of_lt _ hk]
    change ((toFib V k).symm (lamGrading V (f x) ⟨k,hk⟩)).compContinuousLinearMap _ = _
    rw [lamGrading_apply, map_smul]
    ext v
    simp
  · rw [TForm.grade_apply, C.unfrm_apply_of_not_lt _ hk, C.unfrm_apply_of_not_lt _ hk]
    exact (smul_zero (A := Alt V k) (degreeSign k)).symm

omit [MeasurableSpace V] [BorelSpace V] [TopologicalSpace Q] in
theorem act_grade (g : Q) (ω : TForm V) : TForm.act g ω.grade = (TForm.act g ω).grade := by
  funext k x
  ext v
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem actRaw_grade (g : Q) (f : V → Lam V) (x : V) :
    C.actRaw g (fun y => lamGrading V (f y)) x = lamGrading V (C.actRaw g f x) := by
  unfold actRaw
  rw [C.unfrm_grade,act_grade,C.frmT_grade]

theorem Jraw_grade (c : ℂ) (f : V → Lam V) :
    (C.Jraw (-c,fun x => lamGrading V (f x))).1 = (C.Jraw (c,f)).1 ∧
    (C.Jraw (-c,fun x => lamGrading V (f x))).2 = fun x => -lamGrading V ((C.Jraw (c,f)).2 x) := by
  unfold Jraw
  rw [C.unfrm_grade]
  have h := C.Jaug_grade (c,C.unfrm f)
  change C.Jaug (-c,(C.unfrm f).grade) = -augGrade (C.Jaug (c,C.unfrm f)) at h
  rw [h]
  refine ⟨neg_neg _,funext fun x => ?_⟩
  change C.frmT (-(C.Jaug (c,C.unfrm f)).2.grade) x = _
  rw [C.frmT_negation,Pi.neg_apply,C.frmT_grade]


end Bost.Lafforgue.Chart
