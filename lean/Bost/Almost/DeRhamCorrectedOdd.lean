module

public import Bost.Almost.DeRhamCorrectedContraction
public import Bost.Almost.DeRhamCorrectionGrading
public import Bost.Almost.DeRhamFieldGrade

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {t s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem thetaFormOp_grade (a : ℝ) (h : s = t-a) (x : C.wLp t p) :
    C.thetaFormOp a h (C.weightedFormGrading t p x) =
      C.weightedFormGrading s p (C.thetaFormOp a h x) := by
  apply Subtype.ext
  apply AEEqFun.ext
  have hleft := C.th_coe_thetaAmb a (C.weightedFormGrading t p x).val
  have hright := C.th_coe_thetaAmb a x.val
  filter_upwards [hleft,hright,C.weightedFormGrading_apply x,
    C.weightedFormGrading_apply (C.thetaFormOp a h x)] with v h₁ h₂ h₃ h₄
  change C.thetaAmb a (C.weightedFormGrading t p x).val v =
    (C.weightedFormGrading s p (C.thetaFormOp a h x)).val v
  rw [h₁,h₄]
  change (_ : ℂ) • (C.weightedFormGrading t p x).val v =
    lamGrading V (C.thetaAmb a x.val v)
  rw [h₃,h₂]
  exact (map_smul (lamGrading V) _ _).symm

theorem deRhamHomotopyRight_grade (hs : C.region s p) (x : C.wLp s p) :
    C.deRhamHomotopyRight (C.weightedFormGrading s p x) =
      -C.weightedFormGrading s p (C.deRhamHomotopyRight x) := by
  apply Subtype.ext
  have h₁ := (C.Jop_apply hs (0,C.weightedFormGrading s p x)).2
  have h₂ := (C.Jop_apply hs (0,x)).2
  have h₃ := congrArg Prod.snd (C.JAmb_grade_weighted hs (0,x))
  change (C.deRhamHomotopyRight (C.weightedFormGrading s p x)).val =
    -(C.lamGradingAmb (C.deRhamHomotopyRight x).val)
  change (C.deRhamHomotopyRight (C.weightedFormGrading s p x)).val =
    (C.JAmb (0,(C.weightedFormGrading s p x).val)).2 at h₁
  change (C.deRhamHomotopyRight x).val = (C.JAmb (0,x.val)).2 at h₂
  simp only [hatGradingAmb,C.hatEmbed_apply,neg_zero,Prod.snd_neg] at h₃
  have h := h₁.trans h₃
  exact h.trans (congrArg (fun u => -C.lamGradingAmb u) h₂.symm)

theorem deRhamThetaJForm_grade (a : ℝ) (hz : C.regionA t a p) (x : C.wLp t p) :
    C.deRhamThetaJForm a (C.weightedFormGrading t p x) =
      -C.weightedFormGrading t p (C.deRhamThetaJForm a x) := by
  rw [C.deRhamThetaJForm_conj _ hz,C.deRhamThetaJForm_conj _ hz]
  rw [C.thetaFormOp_grade,C.deRhamHomotopyRight_grade hz.2.2,map_neg,C.thetaFormOp_grade]

attribute [local irreducible] thetaGraphDifferential Edom testGraph weightedFormGrading rhoWedgeOp
  deRhamCorrectionGraph KOp

variable (hp₁ : 1 < p) (hp : p ≠ ∞)

local notation "Γ" => C.deRhamRightGrade (s := t) (p := p)
local notation "G" => C.weightedFormGrading t p

include hp₁ hp in
theorem deRhamThetaGraphD_odd (a : ℝ) :
    C.thetaGraphDifferential (t := t) (p := p) a * Γ = -(Γ * C.thetaGraphDifferential a) := by
  apply ContinuousLinearMap.ext
  intro x
  apply C.Edom_first_injective_all hp₁ hp
  change (C.thetaGraphDifferential a (Γ x)).val.1 = -G (C.thetaGraphDifferential a x).val.1
  have e₁ := C.thetaGraphDifferential_first (t := t) (p := p) a (Γ x)
  have e₂ := C.thetaGraphDifferential_first (t := t) (p := p) a x
  refine e₁.trans (Eq.trans ?_ (congrArg (fun v => -G v) e₂).symm)
  change -G x.val.2+(a:ℂ) • C.rhoWedgeOp t p (G x.val.1) =
    -G (x.val.2+(a:ℂ) • C.rhoWedgeOp t p x.val.1)
  rw [C.rhoWedgeOp_grade,map_add,map_smul,smul_neg,neg_add]

include hp₁ hp in
theorem deRhamThetaGraphJ_odd (a : ℝ) (hz : C.regionA t a p) :
    C.deRhamThetaJ a hz * Γ = -(Γ * C.deRhamThetaJ a hz) := by
  apply ContinuousLinearMap.ext
  intro x
  apply C.Edom_first_injective_all hp₁ hp
  change (C.deRhamThetaJ a hz (Γ x)).val.1 = -G (C.deRhamThetaJ a hz x).val.1
  exact (C.deRhamThetaJ_first a hz (Γ x)).trans ((C.deRhamThetaJForm_grade a hz x.val.1).trans
    (congrArg (fun v => -G v) (C.deRhamThetaJ_first a hz x)).symm)

variable (a : ℝ) (n : ℕ)
    (hG : ‖((a/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t) (p := p) * C.localKGraph (s := t) hp‖ < 1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p * C.KOp (s := t) hp‖ < 1)

local notation "S" => C.deRhamCorrectionGraph (t := t) (p := p) hp a n hG

include hp₁ hA in
theorem deRhamCorrectionGraph_even : Commute (S).val Γ := by
  have h := C.correctionAmbient_even hp a n hA
  apply ContinuousLinearMap.ext
  intro x
  apply C.Edom_first_injective_all hp₁ hp
  change ((S).val (Γ x)).val.1 = G ((S).val x).val.1
  exact (C.deRhamCorrection_first hp a n hG hA (Γ x)).trans
    ((congrArg (fun T : C.wLp t p →L[ℂ] C.wLp t p => T x.val.1) h.eq).trans
      (congrArg G (C.deRhamCorrection_first hp a n hG hA x)).symm)

private theorem odd_unitConj {R : Type*} [Ring R] (u : Rˣ) (d g : R)
    (hu : Commute u.val g) (hd : d*g=-(g*d)) :
    (u⁻¹.val*d*u.val)*g=-(g*(u⁻¹.val*d*u.val)) := by
  have hu' : u⁻¹.val*g=g*u⁻¹.val := by
    calc
      _ = u⁻¹.val*g*(u.val*u⁻¹.val) := by rw [u.mul_inv,mul_one]
      _ = u⁻¹.val*(g*u.val)*u⁻¹.val := by noncomm_ring
      _ = _ := by rw [← hu.eq,← mul_assoc u⁻¹.val u.val g,u.inv_mul,one_mul]
  calc
    _ = u⁻¹.val*(d*(u.val*g)) := by noncomm_ring
    _ = u⁻¹.val*((d*g)*u.val) := by rw [hu.eq,mul_assoc]
    _ = -(u⁻¹.val*g*d*u.val) := by rw [hd]; noncomm_ring
    _ = _ := by rw [hu']; noncomm_ring

include hp₁ hA in
theorem deRhamCorrectedD_odd :
    C.deRhamCorrectedD hp a n hG * Γ = -(Γ * C.deRhamCorrectedD hp a n hG) := by
  exact odd_unitConj (R := C.Edom t p →L[ℂ] C.Edom t p) S
    (C.thetaGraphDifferential a) Γ (C.deRhamCorrectionGraph_even hp₁ hp a n hG hA)
    (C.deRhamThetaGraphD_odd hp₁ hp a)

include hp₁ hA in
theorem deRhamCorrectedJ_odd (hz : C.regionA t a p) :
    C.deRhamCorrectedJ hp a n hG hz * Γ = -(Γ * C.deRhamCorrectedJ hp a n hG hz) := by
  exact odd_unitConj (R := C.Edom t p →L[ℂ] C.Edom t p) S
    (C.deRhamThetaJ a hz) Γ (C.deRhamCorrectionGraph_even hp₁ hp a n hG hA)
    (C.deRhamThetaGraphJ_odd hp₁ hp a hz)

end Bost.Lafforgue.Chart
