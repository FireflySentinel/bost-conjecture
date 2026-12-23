module

public import Bost.Lafforgue.Poincare.Action
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def degreeSign (k : ℕ) : ℂ := if Even k then 1 else -1

@[simp] theorem degreeSign_zero : degreeSign 0 = 1 := by simp [degreeSign]

@[simp] theorem degreeSign_succ (k : ℕ) : degreeSign (k+1) = -degreeSign k := by
  by_cases h : Even k <;> simp [degreeSign, Nat.even_add_one, Nat.not_even_iff_odd.symm, h]

@[simp] theorem degreeSign_mul_self (k : ℕ) : degreeSign k * degreeSign k = 1 := by
  by_cases h : Even k <;> simp [degreeSign, h]

def TForm.grade (ω : TForm V) : TForm V := fun k x => degreeSign k • ω k x

@[simp] theorem TForm.grade_apply (ω : TForm V) (k : ℕ) (x : V) :
    ω.grade k x = degreeSign k • ω k x := rfl

theorem TForm.grade_grade (ω : TForm V) : ω.grade.grade = ω := by
  funext k x
  rw [TForm.grade_apply, TForm.grade_apply, smul_smul, degreeSign_mul_self, one_smul]

theorem TForm.IsTest.grade {ω : TForm V} (hω : ω.IsTest) : ω.grade.IsTest := by
  intro k
  by_cases he : Even k
  · have h : ω.grade k = ω k := funext fun x => by simp [TForm.grade, degreeSign, he]
    rw [h]
    exact hω k
  · have h : ω.grade k = -(ω k) := funext fun x => by
      rw [TForm.grade_apply, degreeSign, ite_eq_right he]
      exact neg_one_smul ℂ (ω k x)
    rw [h]
    exact ⟨(hω k).1.neg, (hω k).2.neg⟩

theorem TForm.grade_d (ω : TForm V) : ω.grade.d = -ω.d.grade := by
  have h (k : ℕ) (x : V) : ω.grade.d k x = -(ω.d.grade k x) := by
    cases k with
    | zero => simp [TForm.d]
    | succ k =>
      change extDeriv (fun y => degreeSign k • ω k y) x =
        -(degreeSign (k+1) • extDeriv (ω k) x)
      rw [degreeSign_succ, neg_smul, neg_neg]
      by_cases he : Even k
      · simp only [degreeSign, he, ite_eq_left, one_smul]
      · have hneg : (fun y => degreeSign k • ω k y) = -(ω k) := funext fun y => by
          rw [degreeSign, ite_eq_right he]
          exact neg_one_smul ℂ (ω k y)
        rw [hneg, degreeSign, ite_eq_right he, neg_one_smul]
        simpa only [neg_one_smul] using (extDeriv_fun_smul (-1 : ℝ) (ω k) (x := x))
  funext k x
  exact h k x

def lamGrading (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Lam V ≃ₗᵢ[ℂ] Lam V :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k =>
    if Even k.val then LinearIsometryEquiv.refl ℂ (Fib V k.val) else LinearIsometryEquiv.neg ℂ

@[simp] theorem lamGrading_apply (a : Lam V) (k : Fin (Module.finrank ℝ V + 1)) :
    lamGrading V a k = degreeSign k.val • a k := by
  rw [lamGrading, LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : Even k.val <;> simp [degreeSign, h]

theorem lamGrading_square (a : Lam V) : lamGrading V (lamGrading V a) = a := by
  apply PiLp.ext
  intro k
  rw [lamGrading_apply, lamGrading_apply, smul_smul, degreeSign_mul_self, one_smul]

variable [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem frmT_grade (ω : TForm V) (x : V) : C.frmT ω.grade x = lamGrading V (C.frmT ω x) := by
  apply PiLp.ext
  intro k
  rw [lamGrading_apply]
  change C.frm (ω.grade k.val) x = degreeSign k.val • C.frm (ω k.val) x
  simp only [frm, TForm.grade_apply, ← map_smul]
  congr 1

def lamGradingAmb (f : C.Amb) : C.Amb :=
  C.ambOf (fun x => lamGrading V (f x))

theorem lamGradingAmb_ae (f : C.Amb) :
    (C.lamGradingAmb f : V → Lam V) =ᵐ[C.vol] fun x => lamGrading V (f x) :=
  C.pt_coe_ambOf ((lamGrading V).continuous.comp_aestronglyMeasurable f.aestronglyMeasurable)

theorem lamGradingAmb_mem {s : ℝ} {p : ℝ≥0∞} (f : C.wLp s p) :
    C.lamGradingAmb f.val ∈ C.wLp s p := by
  refine f.property.congr_norm ((pt_continuous_wt s).aestronglyMeasurable.smul
    (C.lamGradingAmb f.val).aestronglyMeasurable) ?_
  filter_upwards [C.lamGradingAmb_ae f.val] with x hx
  rw [hx, norm_smul, norm_smul, (lamGrading V).norm_map]

def weightedFormGradeLin (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : C.wLp s p →ₗ[ℂ] C.wLp s p where
  toFun f := ⟨C.lamGradingAmb f.val, C.lamGradingAmb_mem f⟩
  map_add' f g := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [C.lamGradingAmb_ae (f.val+g.val), C.lamGradingAmb_ae f.val, C.lamGradingAmb_ae g.val,
      AEEqFun.coeFn_add f.val g.val, AEEqFun.coeFn_add (C.lamGradingAmb f.val) (C.lamGradingAmb g.val)]
      with x h1 h2 h3 h4 h5
    change C.lamGradingAmb (f.val+g.val) x = (C.lamGradingAmb f.val+C.lamGradingAmb g.val) x
    rw [h1,h4,h5,Pi.add_apply,Pi.add_apply,h2,h3,map_add]
  map_smul' a f := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [C.lamGradingAmb_ae (a • f.val), C.lamGradingAmb_ae f.val,
      AEEqFun.coeFn_smul a f.val, AEEqFun.coeFn_smul a (C.lamGradingAmb f.val)] with x h1 h2 h3 h4
    change C.lamGradingAmb (a • f.val) x = (a • C.lamGradingAmb f.val) x
    rw [h1,h3,h4,Pi.smul_apply,Pi.smul_apply,h2,map_smul]

theorem weightedFormGradeLin_norm (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : C.wLp s p) :
    ‖C.weightedFormGradeLin s p f‖ = ‖f‖ := by
  rw [C.norm_wLp, C.norm_wLp]
  congr 1
  refine eLpNorm_congr_norm_ae ((pt_continuous_wt s).aestronglyMeasurable.smul
    (C.lamGradingAmb f.val).aestronglyMeasurable) f.property.aestronglyMeasurable ?_
  filter_upwards [C.lamGradingAmb_ae f.val] with x hx
  change ‖wt s x • C.lamGradingAmb f.val x‖ = ‖wt s x • f.val x‖
  rw [hx,norm_smul,norm_smul,(lamGrading V).norm_map]

def weightedFormGrading (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : C.wLp s p →L[ℂ] C.wLp s p :=
  (C.weightedFormGradeLin s p).mkContinuous 1 (fun f => by rw [one_mul,C.weightedFormGradeLin_norm])

theorem weightedFormGrading_apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : C.wLp s p) :
    (((C.weightedFormGrading s p f : C.wLp s p) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      fun x => lamGrading V ((f : C.Amb) x) := C.lamGradingAmb_ae f.val

theorem weightedFormGrading_square {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : C.wLp s p) :
    C.weightedFormGrading s p (C.weightedFormGrading s p f) = f := by
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [C.weightedFormGrading_apply (C.weightedFormGrading s p f),
    C.weightedFormGrading_apply f] with x h1 h2
  rw [h1, h2, lamGrading_square]

end Chart

end Bost.Lafforgue
