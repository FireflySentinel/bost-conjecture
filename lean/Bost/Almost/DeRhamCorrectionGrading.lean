module

public import Bost.Almost.GradeRaw
public import Bost.Almost.DeRhamCorrection
public import Bost.Almost.ThetaGraphTransport
public import Bost.Almost.DeRhamCorrectionCovariance

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

theorem Kraw_grade (f : V → Lam V) : C.Kraw (fun x => lamGrading V (f x))=fun x => -lamGrading V (C.Kraw f x) := by
  unfold Kraw
  rw [C.unfrm_grade,C.Kloc_grade,C.frmT_negation]
  funext x
  rw [Pi.neg_apply,C.frmT_grade]

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeRaw_grade (β : V → V →L[ℝ] ℝ) (f : V → Lam V) :
    C.wedgeRaw β (fun x => lamGrading V (f x))=fun x => -lamGrading V (C.wedgeRaw β f x) := by
  unfold wedgeRaw
  rw [C.unfrm_grade,wedge_grade,C.frmT_negation]
  funext x
  rw [Pi.neg_apply,C.frmT_grade]

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeField_grade (β : V → V →L[ℝ] ℝ) (x : V) (a : Lam V) :
    C.wedgeField β x (lamGrading V a)=-lamGrading V (C.wedgeField β x a) := by
  have h := congrFun (C.wedgeRaw_grade β (fun _ => a)) x
  exact (C.wedgeField_apply β x (fun _ => lamGrading V a)).trans (h.trans (congrArg (fun z => -lamGrading V z) (C.wedgeField_apply β x (fun _ => a)).symm))

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p≠∞)

local notation "Γ" => C.weightedFormGrading s p
local notation "K" => C.KOp (s:=s) hp
local notation "W" => C.rhoWedgeOp s p
local instance : CompleteSpace (C.wLp s p →L[ℂ] C.wLp s p) := correction_clmComplete

theorem KOp_grade_raw (x : C.wLp s p) :
    ((K (Γ x) : C.Amb) : V→Lam V) =ᵐ[C.vol] fun z => -lamGrading V ((K x).val z) := by
  have h := C.KOp_coe hp (Γ x)
  have he : C.Kraw ((Γ x).val : V→Lam V)=C.Kraw (fun z => lamGrading V (x.val z)) :=
    C.Kraw_congr_ae (C.weightedFormGrading_apply x)
  have hRaw := h.trans (Eventually.of_forall (congrFun he))
  rw [C.Kraw_grade] at hRaw
  exact hRaw.trans ((C.KOp_coe hp x).symm.mono (fun _ hz => congrArg (fun y => -lamGrading V y) hz))

theorem weightedFormGrading_neg_coe (x : C.wLp s p) :
    ((-(Γ x) : C.wLp s p).val : V→Lam V) =ᵐ[C.vol] fun z => -lamGrading V (x.val z) :=
  (AEEqFun.coeFn_neg ((Γ x):C.Amb)).trans ((C.weightedFormGrading_apply x).mono fun _ hz => congrArg Neg.neg hz)

theorem KOp_grade (x : C.wLp s p) : K (Γ x)=-(Γ (K x)) :=
  Subtype.ext (AEEqFun.ext ((C.KOp_grade_raw hp x).trans (C.weightedFormGrading_neg_coe (K x)).symm))

theorem rhoWedgeOp_grade_raw (x : C.wLp s p) :
    ((W (Γ x) : C.Amb) : V→Lam V) =ᵐ[C.vol] fun z => -lamGrading V ((W x).val z) := by
  filter_upwards [C.rhoWedgeOp_coe (Γ x),C.weightedFormGrading_apply x,C.rhoWedgeOp_coe x] with z h₁ h₂ h₃
  exact h₁.trans ((congrArg (C.wedgeField (fderiv ℝ rhoP) z) h₂).trans ((C.wedgeField_grade (fderiv ℝ rhoP) z (x.val z)).trans (congrArg (fun y => -lamGrading V y) h₃).symm))

theorem rhoWedgeOp_grade (x : C.wLp s p) : W (Γ x)=-(Γ (W x)) :=
  Subtype.ext (AEEqFun.ext ((C.rhoWedgeOp_grade_raw x).trans (C.weightedFormGrading_neg_coe (W x)).symm))

theorem correctionStep_even_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [CompleteSpace (X→L[ℂ] X)] (A J G0 : X→L[ℂ] X) (a : ℝ) (hA : ‖((a:ℂ) • A)*J‖<1)
    (hW : ∀ x, A (G0 x)=-(G0 (A x))) (hK : ∀ x, J (G0 x)=-(G0 (J x))) :
    Commute (differentialStepUnit ((a:ℂ) • A) J hA).val G0 := by
  rw [differentialStepUnit_val]
  apply ContinuousLinearMap.ext
  intro x
  change G0 x+(a:ℂ) • A (J (G0 x))=G0 (x+(a:ℂ) • A (J x))
  rw [hK,map_neg,hW,neg_neg,map_add,map_smul]

theorem correctionAmbientStep_even (a : ℝ) (hA : ‖((a:ℂ) • W)*K‖ < 1) :
    Commute (C.deRhamCorrectionAmbientStep (t:=s) hp a hA).val Γ :=
  correctionStep_even_aux W K Γ a hA (C.rhoWedgeOp_grade) (C.KOp_grade hp)

theorem correctionAmbient_even (a : ℝ) (n : ℕ) (hA : ‖((a/n:ℝ):ℂ) • W*K‖ < 1) :
    Commute (C.deRhamCorrectionAmbient (t:=s) hp a n hA).val Γ := by
  have h (m : ℕ) : Commute (orderedStepUnits (fun _ => C.deRhamCorrectionAmbientStep (t:=s) hp (a/n) hA) m).val Γ := by
    induction m with
    | zero => exact Commute.one_left _
    | succ m hm => exact (C.correctionAmbientStep_even hp _ _).mul_left hm
  exact h n

end Bost.Lafforgue.Chart
