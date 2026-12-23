module

public import Bost.Almost.DeRhamAmbientPolynomial
public import Bost.Almost.DeRhamThetaGroupParameter
public import Bost.Almost.DeRhamDifferentialPolynomialError

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    {C : Chart V Q}

def AmbientFormOperator.shift (T : C.AmbientFormOperator) (a : ℝ) : C.AmbientFormOperator where
  raw x := C.thetaAmb (-a) (T.raw (C.thetaAmb a x))
  op s p _ hp :=
    (C.thetaFormOp (t := s-a) (s := s) (-a) (by ring)).comp
      ((T.op (s-a) p hp).comp (C.thetaFormOp (t := s) (s := s-a) a rfl))
  embed s p _ hp x := by
    rw [comp_apply,comp_apply,C.thetaFormOp_amb,T.embed,C.thetaFormOp_amb]

def AmbientFormOperator.toCompatible (T : C.AmbientFormOperator) : C.CompatibleOperator where
  raw := T.toAllWeight.raw
  op s p _ hs := T.toAllWeight.op s p hs.2.1
  embed s p _ hs x := T.toAllWeight.embed s p hs.2.1 x

variable (C)

def compatibleDeRhamHomotopy : C.CompatibleOperator where
  raw x := (0,(C.JAmb (0,x.2)).2)
  op s p _ _ := (0 : ℂ →L[ℂ] ℂ).prodMap (C.deRhamHomotopyRight (s := s) (p := p))
  embed _s _p _ hs x := Prod.ext rfl (C.Jop_apply hs (0,x.2)).2

def compatibleDeRhamProjection : C.CompatibleOperator where
  raw x := (0,(C.JAmb (0,x.2)).1 • C.oneAmb)
  op s p _ hs := (0 : ℂ →L[ℂ] ℂ).prodMap
    (scalarRankMap (C.deRhamAugmentationCoefficient (s := s) (p := p)) (C.oneW hs))
  embed s p _ hs x := by
    refine Prod.ext rfl ?_
    change (((C.Jop s p (0,x.2)).1 • C.oneW hs : C.wLp s p) : C.Amb)=_
    rw [C.amb_coe_smul,C.coe_oneW,(C.Jop_apply hs (0,x.2)).1]
    rfl

variable {C} (T : C.AmbientFormOperator) (a : ℝ) {t s : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞)

theorem AmbientFormOperator.shift_op (h : s=t+a) :
    (T.shift a).op s p hp=
      (C.thetaFormOp (t := t) (s := s) (-a) (by linarith)).comp
        ((T.op t p hp).comp (C.thetaFormOp (t := s) (s := t) a (by linarith))) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [(T.shift a).embed]
  simp only [comp_apply,C.thetaFormOp_amb,T.embed,AmbientFormOperator.shift]

private theorem thetaFormOp_norm (a : ℝ) (h : s=t-a) :
    ‖C.thetaFormOp a h (p := p)‖≤Real.exp |a| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro x
  exact C.th_norm_theta_le a h x _ rfl

theorem AmbientFormOperator.norm_shift_le (h : s=t+a) :
    ‖(T.shift a).op s p hp‖≤(Real.exp |a|)^2*‖T.op t p hp‖ := by
  rw [T.shift_op a hp h]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h₁ := thetaFormOp_norm (C := C) (p := p) (-a) (show s=t- -a by linarith)
  have h₂ := thetaFormOp_norm (C := C) (p := p) a (show t=s-a by linarith)
  rw [abs_neg] at h₁
  have h₃ := (ContinuousLinearMap.opNorm_comp_le
    (T.op t p hp) (C.thetaFormOp a (show t=s-a by linarith))).trans
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  exact (mul_le_mul h₁ h₃ (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

theorem AmbientFormOperator.shift_inverse_op (_h : s=t+a) :
    ((T.shift a).shift (-a)).op t p hp=T.op t p hp := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [((T.shift a).shift (-a)).embed,T.embed]
  change C.thetaAmb (- -a) (C.thetaAmb (-a) (T.raw (C.thetaAmb a (C.thetaAmb (-a) x.val))))=T.raw x.val
  have he (y : C.Amb) : C.thetaAmb a (C.thetaAmb (-a) y)=y := by
    simpa only [neg_neg] using C.thetaAmb_neg (-a) y
  rw [neg_neg,he,he]

theorem AmbientFormOperator.norm_le_of_shift (h : s=t+a) :
    ‖T.op t p hp‖≤(Real.exp |a|)^2*‖(T.shift a).op s p hp‖ := by
  have he := (T.shift a).norm_shift_le (-a) hp (show t=s+ -a by linarith)
  rw [T.shift_inverse_op a hp h,abs_neg] at he
  exact he

end Bost.Lafforgue.Chart

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

def compatibleChartAction (g : Q) : C.CompatibleOperator where
  raw x := (x.1,C.actAmb g x.2)
  op s p _ hs := C.hatActOp s p hs.2.2.1.le g
  embed _ _ _ hs x := Prod.ext (C.hatActOp_fst hs.2.2.1.le g x) (C.hatActOp_amb hs.2.2.1.le g x)

def compatibleChartWeight (a : ℝ) (g : Q) : C.CompatibleOperator where
  raw := C.hatMultiplierAmb (C.realWeightRatio a g)
  op _ _ _ _ := C.hatWeightOp a g
  embed _ _ _ _ _ := rfl

def compatibleTwistedConj (a : ℝ) (g : Q) (T : C.CompatibleOperator) : C.CompatibleOperator :=
  (C.compatibleChartWeight (-a) g).comp ((C.compatibleChartAction g).comp
    (T.comp ((C.compatibleChartAction g⁻¹).comp (C.compatibleChartWeight a g))))

def compatibleCorrectedContractionPolynomial (T : C.CompatibleOperator) (a : ℝ) (n N : ℕ) :
    C.CompatibleOperator :=
  let W := C.allWeightWedge
  let K := C.allWeightK
  let U := (C.correctionStepPolynomial W K a n).pow n
  let I := (((W.smul (-((a/n:ℝ):ℂ))).mul K).geometric N).pow n
  ((I.shift a).toCompatible).comp (T.comp ((U.shift a).toCompatible))

def contractionGroupFirstPolynomial (a : ℝ) (n N : ℕ) (g : Q) : C.CompatibleOperator :=
  let J := C.compatibleCorrectedContractionPolynomial C.compatibleDeRhamHomotopy a n N
  (C.compatibleTwistedConj a g J).sub J

def contractionGroupSecondPolynomial (a : ℝ) (n N : ℕ) (g : Q) : C.CompatibleOperator :=
  let J := C.compatibleCorrectedContractionPolynomial C.compatibleDeRhamHomotopy a n N
  let P := C.compatibleCorrectedContractionPolynomial C.compatibleDeRhamProjection a n N
  let B := ((C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N).shift a).toCompatible
  let Jg := C.compatibleTwistedConj a g J
  let Pg := C.compatibleTwistedConj a g P
  let Bg := C.compatibleTwistedConj a g B
  (((J.comp B).sub (Jg.comp Bg)).add (P.sub Pg)).add ((B.comp J).sub (Bg.comp Jg))

end Bost.Lafforgue.Chart

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {t a : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hz : C.regionA t a p)

local notation "X" => ℂ × C.wLp t p
local notation "Y" => ℂ × C.wLp (t+a) p
local notation "I" => C.thetaInOp t a p
local notation "O" => C.thetaOutOp t a p
local notation:max "A" g:max => C.hatActOp t p (And.left hz) g
local notation "S" => t+a

private theorem thetaIn_form (y : X) : (I y).2=C.thetaFormOp (-a) (by ring : S=t- -a) y.2 := by
  apply Subtype.ext
  exact C.thetaInOp_amb y

private theorem thetaOut_form (y : Y) : (O y).2=C.thetaFormOp a (by ring : t=S-a) y.2 := by
  apply Subtype.ext
  exact C.thetaOutOp_amb y

def thetaConjugateCLM (T : X →L[ℂ] X) : Y →L[ℂ] Y := (I).comp (T.comp O)

theorem thetaConjugateCLM_comp (T U : X →L[ℂ] X) :
    C.thetaConjugateCLM (a := a) (T.comp U)=(C.thetaConjugateCLM (a := a) T).comp (C.thetaConjugateCLM (a := a) U) := by
  apply ContinuousLinearMap.ext
  intro x
  change I (T (U (O x)))=I (T (O (I (U (O x)))))
  rw [C.thetaOutIn]

theorem thetaConjugateCLM_sub (T U : X →L[ℂ] X) :
    C.thetaConjugateCLM (a := a) (T-U)=C.thetaConjugateCLM (a := a) T-C.thetaConjugateCLM (a := a) U := by
  apply ContinuousLinearMap.ext
  intro x
  exact (I).map_sub (T (O x)) (U (O x))

theorem thetaConjugateCLM_add (T U : X →L[ℂ] X) :
    C.thetaConjugateCLM (a := a) (T+U)=C.thetaConjugateCLM (a := a) T+C.thetaConjugateCLM (a := a) U := by
  apply ContinuousLinearMap.ext
  intro x
  exact (I).map_add (T (O x)) (U (O x))

theorem compatibleTwistedConj_op (g : Q) (T : C.CompatibleOperator) (T₀ : X →L[ℂ] X)
    (h : T.op S p hz.2.2 = C.thetaConjugateCLM (a := a) T₀) :
    (C.compatibleTwistedConj a g T).op S p hz.2.2 =
      C.thetaConjugateCLM (a := a) ((A g).comp (T₀.comp (A g⁻¹))) := by
  apply ContinuousLinearMap.ext
  intro x
  let L := (C.hatWeightOp (s := S) (p := p) (-a) g).comp (C.hatActOp S p hz.2.2.2.2.1.le g)
  let R := (C.hatActOp S p hz.2.2.2.2.1.le g⁻¹).comp (C.hatWeightOp (s := S) (p := p) a g)
  change L (T.op S p hz.2.2 (R x))=I (A g (T₀ (A g⁻¹ (O x))))
  have hL (y : Y) : L y=I (A g (O y)) := (C.thetaInActOut hz g y).symm
  have hR (y : Y) : R y=I (A g⁻¹ (O y)) := (C.thetaInActInvOut hz g y).symm
  rw [h,hL,hR]
  change I (A g (O (I (T₀ (O (I (A g⁻¹ (O x))))))))=_
  rw [C.thetaOutIn,C.thetaOutIn]

theorem AmbientFormOperator.shift_op_thetaConjugate (T : C.AmbientFormOperator) (hp : p ≠ ∞) :
    (T.shift a).toAllWeight.op S p hp =
      C.thetaConjugateCLM (a := a) ((0 : ℂ →L[ℂ] ℂ).prodMap (T.op t p hp)) := by
  apply ContinuousLinearMap.ext
  intro x
  change (0,(T.shift a).op S p hp x.2)=I (0,T.op t p hp (O x).2)
  refine Prod.ext (C.thetaInOp_fst (0,T.op t p hp (O x).2)).symm ?_
  change (T.shift a).op S p hp x.2=(I (0,T.op t p hp (O x).2)).2
  rw [T.shift_op (t := t) a hp rfl,C.thetaIn_form,C.thetaOut_form]
  rfl

theorem compatibleDeRhamHomotopy_op :
    C.compatibleDeRhamHomotopy.op S p hz.2.2 =
      C.thetaConjugateCLM (a := a) ((0 : ℂ →L[ℂ] ℂ).prodMap (C.deRhamThetaJForm (t := t) (p := p) a)) := by
  apply ContinuousLinearMap.ext
  intro x
  let j := C.deRhamHomotopyRight (s := S) (p := p)
  let J := C.deRhamThetaJForm (t := t) (p := p) a
  change (0,j x.2)=I (0,J (O x).2)
  refine Prod.ext (C.thetaInOp_fst (0,J (O x).2)).symm ?_
  change j x.2=(I (0,J (O x).2)).2
  rw [C.thetaIn_form,C.deRhamThetaJForm_conj a hz,C.thetaOut_form]
  rw [C.thetaFormOp_inverse a (by ring : t=S-a),C.thetaFormOp_inverse a (by ring : t=S-a)]

theorem compatibleDeRhamProjection_op :
    C.compatibleDeRhamProjection.op S p hz.2.2 = C.thetaConjugateCLM (a := a) ((0 : ℂ →L[ℂ] ℂ).prodMap
      (scalarRankMap (C.deRhamThetaAugCoeff (t := t) (p := p) a) (C.deRhamThetaOne a hz))) := by
  apply ContinuousLinearMap.ext
  intro x
  let e := C.deRhamThetaOne a hz
  let ℓ := C.deRhamThetaAugCoeff (t := t) (p := p) a
  change (0,C.deRhamAugmentationCoefficient x.2 • C.oneW hz.2.2)=I (0,ℓ (O x).2 • e)
  refine Prod.ext (C.thetaInOp_fst (0,ℓ (O x).2 • e)).symm ?_
  rw [C.thetaIn_form,map_smul,C.deRhamThetaAugCoeff_conj a hz,C.thetaOut_form,
    C.thetaFormOp_inverse a (by ring : t=S-a)]
  change _ = C.deRhamAugmentationCoefficient x.2 •
    C.thetaFormOp (-a) (by ring : S=t- -a) (C.thetaFormOp a (by ring : t=S-a) (C.oneW hz.2.2))
  rw [C.thetaFormOp_inverse a (by ring : t=S-a)]

theorem compatibleCorrectedContractionPolynomial_op
    (T : C.CompatibleOperator) (T₀ : C.wLp t p →L[ℂ] C.wLp t p)
    (hT : T.op S p hz.2.2 =
      C.thetaConjugateCLM (a := a) ((0 : ℂ →L[ℂ] ℂ).prodMap T₀))
    (n N : ℕ) :
    let W := C.allWeightWedge
    let K := C.allWeightK
    let U := (C.correctionStepPolynomial W K a n).pow n
    let R := (((W.smul (-((a/n:ℝ):ℂ))).mul K).geometric N).pow n
    (C.compatibleCorrectedContractionPolynomial T a n N).op S p hz.2.2 =
      C.thetaConjugateCLM (a := a) ((0 : ℂ →L[ℂ] ℂ).prodMap (R.op t p hz.2.2.2.1*T₀*U.op t p hz.2.2.2.1)) := by
  let W := C.allWeightWedge
  let K := C.allWeightK
  let U := (C.correctionStepPolynomial W K a n).pow n
  let R := (((W.smul (-((a/n:ℝ):ℂ))).mul K).geometric N).pow n
  let hp := hz.2.2.2.1
  change ((R.shift a).toAllWeight.op S p hp).comp
    ((T.op S p hz.2.2).comp ((U.shift a).toAllWeight.op S p hp)) =
      C.thetaConjugateCLM (a := a) ((0 : ℂ →L[ℂ] ℂ).prodMap (R.op t p hp*T₀*U.op t p hp))
  rw [R.shift_op_thetaConjugate C hp,U.shift_op_thetaConjugate C hp,hT,
    ← C.thetaConjugateCLM_comp (a := a),← C.thetaConjugateCLM_comp (a := a)]
  exact congrArg (C.thetaConjugateCLM (a := a)) (ContinuousLinearMap.ext fun _ => rfl)

theorem compatibleCorrectedTPolynomial_op (w k e : C.AmbientFormOperator) (n N : ℕ) :
    ((C.correctedTPolynomial w k e a n N).shift a).toCompatible.op S p hz.2.2 =
      C.thetaConjugateCLM (a := a) ((0 : ℂ →L[ℂ] ℂ).prodMap
        ((C.correctedTPolynomial w k e a n N).op t p hz.2.2.2.1)) :=
  (C.correctedTPolynomial w k e a n N).shift_op_thetaConjugate C hz.2.2.2.1

end Bost.Lafforgue.Chart
