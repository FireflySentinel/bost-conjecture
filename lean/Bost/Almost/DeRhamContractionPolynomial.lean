module

public import Bost.Almost.DeRhamContractionModel
public import Bost.Almost.DeRhamContractionCommutator

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {t a : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t a p)

local notation "X" => C.wLp t p
local notation "Y" => ℂ × C.wLp (t+a) p
local notation:max "φ" g:max => C.chartConjugation (s := t) (p := p) g
local notation "p₀" => And.left (And.right (And.right (And.right hz)))

def thetaConjugateForm (T : X →L[ℂ] X) : Y →L[ℂ] Y :=
  C.thetaConjugateCLM (a := a) ((0 : ℂ →L[ℂ] ℂ).prodMap T)

private theorem norm_formProdMap (T : X →L[ℂ] X) :
    ‖(0 : ℂ →L[ℂ] ℂ).prodMap T‖=‖T‖ := by
  apply le_antisymm
  · apply opNorm_le_bound _ (norm_nonneg T)
    intro x
    change ‖((0:ℂ),T x.2)‖ ≤ ‖T‖*‖x‖
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact (T.le_opNorm x.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _))
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h := ((0 : ℂ →L[ℂ] ℂ).prodMap T).le_opNorm (0,x)
    change ‖((0:ℂ),T x)‖ ≤ _ at h
    simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using h

private theorem thetaIn_norm_le : ‖C.thetaInOp t a p‖≤Real.exp |a| := by
  rw [thetaInOp_def]
  exact LinearMap.mkContinuous_norm_le _ (Real.exp_pos _).le _

private theorem thetaOut_norm_le : ‖C.thetaOutOp t a p‖≤Real.exp |a| := by
  rw [thetaOutOp_def]
  exact LinearMap.mkContinuous_norm_le _ (Real.exp_pos _).le _

theorem thetaConjugateForm_norm_le (T : X →L[ℂ] X) :
    ‖C.thetaConjugateForm (a := a) T‖≤(Real.exp |a|)^2*‖T‖ := by
  change ‖(C.thetaInOp t a p).comp (((0 : ℂ →L[ℂ] ℂ).prodMap T).comp (C.thetaOutOp t a p))‖≤_
  refine (opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (C.thetaIn_norm_le (t := t) (a := a) (p := p)) (opNorm_comp_le _ _) (norm_nonneg _) (by positivity)).trans ?_
  rw [C.norm_formProdMap]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (C.thetaOut_norm_le (t := t) (a := a) (p := p)) (norm_nonneg _)) (by positivity)).trans_eq (by ring)

theorem norm_le_thetaConjugateForm (T : X →L[ℂ] X) :
    ‖T‖≤(Real.exp |a|)^2*‖C.thetaConjugateForm (a := a) T‖ := by
  let I := C.thetaInOp t a p
  let O := C.thetaOutOp t a p
  have he : (0 : ℂ →L[ℂ] ℂ).prodMap T = O.comp ((C.thetaConjugateForm (a := a) T).comp I) := by
    apply ContinuousLinearMap.ext
    intro x
    change ((0 : ℂ →L[ℂ] ℂ).prodMap T) x = O (I (((0 : ℂ →L[ℂ] ℂ).prodMap T) (O (I x))))
    rw [C.thetaOutIn,C.thetaOutIn]
  rw [← C.norm_formProdMap T,he]
  refine (opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (C.thetaOut_norm_le (t := t) (a := a) (p := p)) (opNorm_comp_le _ _) (norm_nonneg _) (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (C.thetaIn_norm_le (t := t) (a := a) (p := p)) (norm_nonneg _)) (by positivity)).trans_eq (by ring)

theorem thetaConjugateForm_sub (T U : X →L[ℂ] X) :
    C.thetaConjugateForm (a := a) (T-U)=C.thetaConjugateForm (a := a) T-C.thetaConjugateForm (a := a) U := by
  let Z : ℂ →L[ℂ] ℂ := 0
  have h : Z.prodMap (T-U)=Z.prodMap T-Z.prodMap U := by
    exact ContinuousLinearMap.ext fun _ => Prod.ext (sub_self (0 : ℂ)).symm rfl
  simpa only [thetaConjugateForm,← C.thetaConjugateCLM_sub (a := a)] using
    congrArg (C.thetaConjugateCLM (a := a)) h

private theorem thetaConjugateForm_add (T U : X →L[ℂ] X) :
    C.thetaConjugateForm (a := a) (T+U)=C.thetaConjugateForm (a := a) T+C.thetaConjugateForm (a := a) U := by
  let Z : ℂ →L[ℂ] ℂ := 0
  have h : Z.prodMap (T+U)=Z.prodMap T+Z.prodMap U := by
    exact ContinuousLinearMap.ext fun _ => Prod.ext (zero_add (0 : ℂ)).symm rfl
  simpa only [thetaConjugateForm,← C.thetaConjugateCLM_add (a := a)] using
    congrArg (C.thetaConjugateCLM (a := a)) h

private theorem thetaConjugateForm_mul (T U : X →L[ℂ] X) :
    C.thetaConjugateForm (a := a) (T*U)=(C.thetaConjugateForm (a := a) T).comp (C.thetaConjugateForm (a := a) U) := by
  rw [thetaConjugateForm,thetaConjugateForm,thetaConjugateForm,← C.thetaConjugateCLM_comp (a := a)]
  exact congrArg (C.thetaConjugateCLM (a := a)) (ContinuousLinearMap.ext fun _ => rfl)

private theorem compatibleTwistedConj_form_op (g : Q) (T : C.CompatibleOperator) (T₀ : X →L[ℂ] X)
    (h : T.op (t+a) p hz.2.2 = C.thetaConjugateForm (a := a) T₀) :
    (C.compatibleTwistedConj a g T).op (t+a) p hz.2.2 = C.thetaConjugateForm (a := a) (φ g T₀) := by
  rw [C.compatibleTwistedConj_op hz g T ((0 : ℂ →L[ℂ] ℂ).prodMap T₀) h,thetaConjugateForm]
  congr 1

variable (n N : ℕ) (g : Q)

local notation "J" => C.compatibleCorrectedContractionPolynomial C.compatibleDeRhamHomotopy a n N
local notation "P" => C.compatibleCorrectedContractionPolynomial C.compatibleDeRhamProjection a n N
local notation "B" => AmbientFormOperator.toCompatible (AmbientFormOperator.shift (C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N) a)
local notation "j₀" => C.correctedContractionFormPolynomial p₀ a n N (C.deRhamThetaJForm (t := t) (p := p) a)
local notation "p₁" => C.correctedContractionFormPolynomial p₀ a n N
  (scalarRankMap (C.deRhamThetaAugCoeff (t := t) (p := p) a) (C.deRhamThetaOne a hz))
local notation "b₀" => AmbientFormOperator.op (C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N) t p p₀

private theorem compatibleCorrectedContraction_form :
    (J).op (t+a) p hz.2.2 = C.thetaConjugateForm (a := a) j₀ :=
  C.compatibleCorrectedContractionPolynomial_op hz C.compatibleDeRhamHomotopy
    (C.deRhamThetaJForm a) (C.compatibleDeRhamHomotopy_op hz) n N

private theorem compatibleCorrectedProjection_form :
    (P).op (t+a) p hz.2.2 = C.thetaConjugateForm (a := a) p₁ :=
  C.compatibleCorrectedContractionPolynomial_op hz C.compatibleDeRhamProjection
    (scalarRankMap (C.deRhamThetaAugCoeff a) (C.deRhamThetaOne a hz)) (C.compatibleDeRhamProjection_op hz) n N

def contractionGroupFirstNative : X →L[ℂ] X := φ g j₀-j₀

def contractionGroupSecondNative : X →L[ℂ] X :=
  let K := j₀*b₀+p₁+b₀*j₀
  K-φ g K

theorem contractionGroupFirstPolynomial_op :
    (C.contractionGroupFirstPolynomial a n N g).op (t+a) p hz.2.2 =
      C.thetaConjugateForm (a := a) (C.contractionGroupFirstNative hz n N g) := by
  change (C.compatibleTwistedConj a g J).op (t+a) p hz.2.2-(J).op (t+a) p hz.2.2=_
  rw [C.compatibleTwistedConj_form_op hz g _ _ (C.compatibleCorrectedContraction_form hz n N),
    C.compatibleCorrectedContraction_form hz n N,← C.thetaConjugateForm_sub (a := a)]
  rfl

theorem contractionGroupSecondPolynomial_op :
    (C.contractionGroupSecondPolynomial a n N g).op (t+a) p hz.2.2 =
      C.thetaConjugateForm (a := a) (C.contractionGroupSecondNative hz n N g) := by
  let S := t+a
  let Jg := C.compatibleTwistedConj a g J
  let Pg := C.compatibleTwistedConj a g P
  let Bg := C.compatibleTwistedConj a g B
  have hj := C.compatibleCorrectedContraction_form hz n N
  have hp := C.compatibleCorrectedProjection_form hz n N
  have hB : (B).op S p hz.2.2 = C.thetaConjugateForm (a := a) b₀ :=
    C.compatibleCorrectedTPolynomial_op hz C.allWeightWedge C.allWeightK C.allWeightE n N
  have hJg := C.compatibleTwistedConj_form_op hz g J j₀ hj
  have hPg := C.compatibleTwistedConj_form_op hz g P p₁ hp
  have hBg := C.compatibleTwistedConj_form_op hz g B b₀ hB
  change (((J).op S p hz.2.2).comp ((B).op S p hz.2.2)-(Jg.op S p hz.2.2).comp (Bg.op S p hz.2.2))+
    ((P).op S p hz.2.2-Pg.op S p hz.2.2)+
    (((B).op S p hz.2.2).comp ((J).op S p hz.2.2)-(Bg.op S p hz.2.2).comp (Jg.op S p hz.2.2)) = _
  exact map_commutator_eq (φ g) (C.thetaConjugateForm (a := a)) (C.thetaConjugateForm_mul (a := a))
    (C.thetaConjugateForm_add (a := a)) (C.thetaConjugateForm_sub (a := a)) j₀ p₁ b₀ _ _ _ _ _ _
    hj hp hB hJg hPg hBg

theorem contractionGroupNative_error
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) p₀‖<1)
    {ε M : ℝ}
    (hj : ‖C.deRhamCorrectedJForm p₀ a n hA-j₀‖≤ε)
    (hB : ‖C.deRhamCorrectedT p₀ a n hA-b₀‖≤ε)
    (hP : ‖C.deRhamCorrectedPForm p₀ a n hA hz-p₁‖≤ε)
    (hj₀ : ‖C.deRhamCorrectedJForm p₀ a n hA‖≤M)
    (hB₀ : ‖C.deRhamCorrectedT p₀ a n hA‖≤M)
    (hj₁ : ‖j₀‖≤M) (hB₁ : ‖b₀‖≤M) :
    let lam := Real.exp (2*|t| * C.orbitLength g)+1
    ‖C.deRhamContractionGroupFirst p₀ a n hA g-C.contractionGroupFirstNative hz n N g‖≤lam*ε ∧
    ‖C.deRhamContractionGroupSecond p₀ a n hA hz g-C.contractionGroupSecondNative hz n N g‖≤lam*((4*M+1)*ε) := by
  let j := C.deRhamCorrectedJForm p₀ a n hA
  let B₀ := C.deRhamCorrectedT p₀ a n hA
  let P₀ := C.deRhamCorrectedPForm p₀ a n hA hz
  have h := C.contractionGroupModel_error g j B₀ P₀ j₀ b₀ p₁ hj hB hP hj₀ hB₀ hj₁ hB₁
  refine ⟨h.1,?_⟩
  have he : C.deRhamContractionGroupSecond p₀ a n hA hz g =
      (j*B₀+P₀+B₀*j)-φ g (j*B₀+P₀+B₀*j) := conj_commutator_eq (φ g) j B₀ P₀
  rw [he]
  exact h.2

end Bost.Lafforgue.Chart
