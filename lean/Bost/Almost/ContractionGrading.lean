module

public import Bost.Almost.FormGrading
public import Bost.Lafforgue.Poincare.BoundsLin

@[expose] public section

noncomputable section
open MeasureTheory

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem grade_smul (a : ℂ) (ω : TForm V) : (a • ω).grade = a • ω.grade := by
  funext k x
  change degreeSign k • (a • ω k x) = a • (degreeSign k • ω k x)
  exact smul_comm _ _ _

omit [MeasurableSpace V] [BorelSpace V] in
theorem grade_smulFun (a : V → ℝ) (ω : TForm V) :
    (TForm.smulFun a ω).grade = TForm.smulFun a ω.grade := by
  funext k x
  exact smul_comm (degreeSign k) (a x) (ω k x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem grade_constForm (c : ℂ) : (constForm (V := V) c).grade = constForm c := by
  funext k x
  cases k with
  | zero => simp [TForm.grade]
  | succ k =>
    change degreeSign (k+1) • (0 : Alt V (k+1)) = 0
    exact smul_zero (A := Alt V (k+1)) (degreeSign (k+1))

omit [MeasurableSpace V] [BorelSpace V] in
theorem form_neg_smul (a : ℂ) (ω : TForm V) : (-a) • ω = -(a • ω) := by
  funext k x
  exact neg_smul a (ω k x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem form_neg_one_smul (ω : TForm V) : (-1 : ℂ) • ω = -ω := by
  funext k x
  exact neg_one_smul ℂ (ω k x)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem alt_neg_smul {k : ℕ} (a : ℂ) (ω : Alt V k) : (-a) • ω = -(a • ω) :=
  neg_smul a ω

omit [MeasurableSpace V] [BorelSpace V] in
theorem grade_neg (ω : TForm V) : (-ω).grade = -ω.grade := by
  funext k x
  exact smul_neg _ _

namespace Chart

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialAt_grade (u : V) (ω : TForm V) : C.radialAt u ω.grade = -(C.radialAt u ω).grade := by
  funext k x
  change C.radialAt u ω.grade k x = -(degreeSign k • C.radialAt u ω k x)
  rw [← alt_neg_smul (degreeSign k), ← degreeSign_succ, C.sch_radialAt_eq, C.sch_radialAt_eq, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change C.schG (degreeSign (k+1) • ω) k u t x = _
  exact C.sch_G_smul (degreeSign (k+1)) ω k u t x

theorem avgHom_grade (u : V) (ω : TForm V) : C.avgHom u ω.grade = -(C.avgHom u ω).grade := by
  funext k x
  change (∫ y, C.tauW u y • C.radialAt y ω.grade k x ∂C.vol) =
    -(degreeSign k • ∫ y, C.tauW u y • C.radialAt y ω k x ∂C.vol)
  rw [← alt_neg_smul (degreeSign k), ← integral_smul]
  congr 1
  funext y
  rw [C.radialAt_grade]
  change C.tauW u y • -(degreeSign k • C.radialAt y ω k x) =
    (-degreeSign k) • C.tauW u y • C.radialAt y ω k x
  rw [← alt_neg_smul (degreeSign k)]
  exact smul_comm _ _ _

theorem chain_grade (ω : TForm V) (j : ℕ) (xs : Fin (j+1) → V) :
    C.chain j xs ω.grade = degreeSign (j+1) • (C.chain j xs ω).grade := by
  induction j with
  | zero =>
    rw [degreeSign_succ, degreeSign_zero]
    exact (C.avgHom_grade _ _).trans (form_neg_one_smul _).symm
  | succ j ih =>
    simp only [chain, Function.comp_apply, ih, C.sch_avgHom_smul, C.avgHom_grade]
    rw [smul_neg, ← form_neg_smul (degreeSign (j+1)), ← degreeSign_succ]

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedge_grade (a : V → V →L[ℝ] ℝ) (ω : TForm V) :
    TForm.wedge a ω.grade = -(TForm.wedge a ω).grade := by
  funext k x
  cases k with
  | zero => simp [TForm.wedge, TForm.grade]
  | succ k =>
    change wedge1 (a x) (degreeSign k • ω k x) = -(degreeSign (k+1) • wedge1 (a x) (ω k x))
    rw [degreeSign_succ, alt_neg_smul (degreeSign k), neg_neg]
    have h := congrArg (fun ξ : TForm V => ξ (k+1) x) (sch_wedge_smul (degreeSign k) ω a)
    exact h

theorem wedges_grade (ω : TForm V) (j : ℕ) (xs : Fin (j+1) → V) :
    C.wedges j xs ω.grade = degreeSign j • (C.wedges j xs ω).grade := by
  induction j generalizing ω with
  | zero => rw [degreeSign_zero, one_smul]; rfl
  | succ j ih =>
    simp only [wedges, Function.comp_apply, wedge_grade]
    rw [← form_neg_one_smul, C.sch_wedges_smul, ih, smul_smul, neg_one_mul, degreeSign_succ]

theorem epsAt_grade (u : V) (ω : TForm V) : C.epsAt u ω.grade = C.epsAt u ω := by
  unfold epsAt
  congr 1
  funext x
  rw [TForm.grade_apply, degreeSign_zero, one_smul]

theorem termK_grade (ω : TForm V) (j : ℕ) (xs : Fin (j+1) → V) :
    C.termK j xs ω.grade = -(C.termK j xs ω).grade := by
  rw [termK, termK, C.chain_grade, C.sch_wedges_smul, C.wedges_grade, smul_smul,
    degreeSign_succ, neg_mul, degreeSign_mul_self, sch_smulFun_smul, ← grade_smulFun, form_neg_one_smul]

theorem termE_grade (ω : TForm V) (j : ℕ) (xs : Fin (j+1) → V) :
    C.termE j xs ω.grade = (C.termE j xs ω).grade := by
  cases j with
  | zero =>
    change TForm.smulFun (C.tauW (xs 0)) (constForm (C.epsAt (xs 0) ω.grade)) =
      (TForm.smulFun (C.tauW (xs 0)) (constForm (C.epsAt (xs 0) ω))).grade
    rw [C.epsAt_grade, grade_smulFun, grade_constForm]
  | succ j =>
    let c := C.epsAt (xs (Fin.last (j+1))) (C.chain j (Fin.init xs) ω)
    let c' := C.epsAt (xs (Fin.last (j+1))) (C.chain j (Fin.init xs) ω.grade)
    have hc : c' = degreeSign (j+1) * c := by
      dsimp [c,c']
      rw [C.chain_grade, C.sch_epsAt_smul, C.epsAt_grade]
    change TForm.smulFun (C.tauW (xs 0)) (C.wedges (j+1) xs (constForm c')) =
      (TForm.smulFun (C.tauW (xs 0)) (C.wedges (j+1) xs (constForm c))).grade
    rw [hc, sch_constForm_smul, C.sch_wedges_smul, grade_smulFun]
    have h := C.wedges_grade (constForm (V := V) c) (j+1) xs
    rw [grade_constForm] at h
    have h' := congrArg TForm.grade h
    rw [grade_smul, TForm.grade_grade] at h'
    rw [h', sch_smulFun_smul]

theorem Kloc_grade (ω : TForm V) : C.Kloc ω.grade = -(C.Kloc ω).grade := by
  funext k y
  unfold Kloc
  change (∑ j ∈ Finset.range (Module.finrank ℝ V + 1), (-1 : ℝ)^j •
    ∫ xs, C.termK j xs ω.grade k y ∂(Measure.pi fun _ : Fin (j+1) => C.vol)) =
    -(degreeSign k • ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), (-1 : ℝ)^j •
      ∫ xs, C.termK j xs ω k y ∂(Measure.pi fun _ : Fin (j+1) => C.vol))
  rw [← alt_neg_smul (degreeSign k), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he : (fun xs => C.termK j xs ω.grade k y) =
      fun xs => (-degreeSign k) • C.termK j xs ω k y := by
    funext xs
    rw [C.termK_grade]
    exact (alt_neg_smul (degreeSign k) _).symm
  rw [he, integral_smul]
  exact smul_comm _ _ _

theorem Eloc_grade (ω : TForm V) : C.Eloc ω.grade = (C.Eloc ω).grade := by
  funext k y
  change (∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
    ∫ xs, C.termE j xs ω.grade k y ∂(Measure.pi fun _ : Fin (j+1) => C.vol)) =
    degreeSign k • ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
      ∫ xs, C.termE j xs ω k y ∂(Measure.pi fun _ : Fin (j+1) => C.vol)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← integral_smul]
  congr 1
  funext xs
  rw [C.termE_grade]
  rfl

def augGrade (x : ℂ × TForm V) : ℂ × TForm V := (-x.1,x.2.grade)

theorem Jaug_grade (x : ℂ × TForm V) : C.Jaug (augGrade x) = -augGrade (C.Jaug x) := by
  apply Prod.ext
  · change evalZero (C.Eloc x.2.grade 0 0) = -(-evalZero (C.Eloc x.2 0 0))
    rw [C.Eloc_grade, TForm.grade_apply, degreeSign_zero, one_smul, neg_neg]
  · funext k y
    change C.Kloc x.2.grade k y + C.radialAt 0 (C.Eloc x.2.grade) k y =
      -(degreeSign k • (C.Kloc x.2 k y + C.radialAt 0 (C.Eloc x.2) k y))
    rw [C.Kloc_grade, C.Eloc_grade, C.radialAt_grade]
    change -(degreeSign k • C.Kloc x.2 k y) + -(degreeSign k • C.radialAt 0 (C.Eloc x.2) k y) = _
    rw [smul_add, neg_add]

end Chart

end Bost.Lafforgue
