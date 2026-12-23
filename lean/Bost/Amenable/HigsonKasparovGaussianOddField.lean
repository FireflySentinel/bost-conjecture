module

public import Bost.Amenable.HigsonKasparovGaussianPositionDerivative
public import Bost.Amenable.HigsonKasparovGaussianSymbolPath

@[expose] public noncomputable section

open Filter Set Topology MeasureTheory ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def mehlerPositionLinearSymbol (L : E →L[ℝ] ℝ) : C₀(E,ℂ) :=
  linearGaussianC0 L (1/2) (by norm_num)

def mehlerMomentumLinearSymbol (L : E →L[ℝ] ℝ) : C₀(E,ℂ) :=
  linearGaussianC0 L (4*Real.pi^2) (by positivity)

omit [MeasurableSpace E] [BorelSpace E] in
theorem tendsto_mehlerPositionPath :
    Tendsto (fun t => mehlerPositionPath (E:=E) t) zeroFilter (𝓝 positionGaussian) :=
  gaussianC0_tendsto _ heatPositionWidth_pos _ (by norm_num) mehlerPositionWidth_tendsto

omit [MeasurableSpace E] [BorelSpace E] in
theorem tendsto_mehlerMomentumPath :
    Tendsto (fun t => mehlerMomentumPath (E:=E) t) zeroFilter (𝓝 momentumGaussian) :=
  gaussianC0_tendsto _ heatMomentumRatio_pos _ (by positivity) mehlerMomentumWidth_div_sq_tendsto

omit [MeasurableSpace E] [BorelSpace E] in
theorem tendsto_mehlerPositionLinearPath (L : E →L[ℝ] ℝ) :
    Tendsto (fun t => mehlerPositionLinearPath L t) zeroFilter (𝓝 (mehlerPositionLinearSymbol L)) :=
  linearGaussianC0_tendsto L _ heatPositionWidth_pos _ (by norm_num) mehlerPositionWidth_tendsto

omit [MeasurableSpace E] [BorelSpace E] in
theorem tendsto_mehlerMomentumLinearPath (L : E →L[ℝ] ℝ) :
    Tendsto (fun t => mehlerMomentumLinearPath L t) zeroFilter (𝓝 (mehlerMomentumLinearSymbol L)) :=
  linearGaussianC0_tendsto L _ heatMomentumRatio_pos _ (by positivity) mehlerMomentumWidth_div_sq_tendsto

def mehlerPositionLinearElement (L : E →L[ℝ] ℝ) : DeformationAlgebra E :=
  ⟨sandwichSection (mehlerPositionLinearPath L) mehlerMomentumPath mehlerPositionPath
      (mehlerPositionLinearSymbol L) momentumGaussian positionGaussian,
    sandwichSection_mem _ _ _ _ _ _ (tendsto_mehlerPositionLinearPath L)
      tendsto_mehlerMomentumPath tendsto_mehlerPositionPath⟩

def mehlerMomentumLinearElement (L : E →L[ℝ] ℝ) : DeformationAlgebra E :=
  ⟨sandwichSection mehlerPositionPath (mehlerMomentumLinearPath L) mehlerPositionPath
      positionGaussian (mehlerMomentumLinearSymbol L) positionGaussian,
    sandwichSection_mem _ _ _ _ _ _ tendsto_mehlerPositionPath
      (tendsto_mehlerMomentumLinearPath L) tendsto_mehlerPositionPath⟩

def mehlerCorrectionCoefficient (t : Time) : ℂ := (↑(-2*heatPositionWidth t*(t:ℝ)) : ℂ)

theorem tendsto_mehlerCorrectionCoefficient :
    Tendsto mehlerCorrectionCoefficient zeroFilter (𝓝 0) := by
  have h := (mehlerPositionWidth_tendsto.const_mul (-2)).mul time_tendsto_zero
  change Tendsto (fun t : Time => (↑(-2*heatPositionWidth t*(t:ℝ)) : ℂ)) zeroFilter (𝓝 0)
  have h' := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  simpa only [mul_zero,Complex.ofReal_zero,Function.comp_def,heatPositionWidth] using h'

omit [MeasurableSpace E] [BorelSpace E] in
theorem tendsto_mehlerCorrectionSymbol (p : E) :
    Tendsto (fun t => mehlerCorrectionCoefficient t • mehlerPositionLinearPath (innerSL ℝ p) t)
      zeroFilter (𝓝 (0 : C₀(E,ℂ))) := by
  simpa only [zero_smul] using tendsto_mehlerCorrectionCoefficient.smul
    (tendsto_mehlerPositionLinearPath (innerSL ℝ p))

def mehlerCorrectionPath (p : E) : SymbolPath E :=
  boundedTimeField (fun t => mehlerCorrectionCoefficient t • mehlerPositionLinearPath (innerSL ℝ p) t)
    ((show Continuous mehlerCorrectionCoefficient from by
        unfold mehlerCorrectionCoefficient
        exact Complex.continuous_ofReal.comp ((continuous_const.mul continuous_heatPositionWidth).mul continuous_subtype_val)).smul
      (mehlerPositionLinearPath (innerSL ℝ p)).continuous)
    0 (tendsto_mehlerCorrectionSymbol p)

def mehlerCorrectionElement (p : E) : DeformationAlgebra E :=
  ⟨sandwichSection (mehlerCorrectionPath p) mehlerMomentumPath mehlerPositionPath 0 momentumGaussian positionGaussian,
    sandwichSection_mem _ _ _ _ _ _ (tendsto_mehlerCorrectionSymbol p)
      tendsto_mehlerMomentumPath tendsto_mehlerPositionPath⟩

def mehlerDirectionalElement (p : E) : DeformationAlgebra E :=
  mehlerCorrectionElement p + Complex.I • mehlerMomentumLinearElement (momentumFunctional p)

theorem mehlerDirectionalElement_zero (p : E) :
    evaluationZero (mehlerDirectionalElement p) =
      Complex.I • c0Product (positionGaussian*positionGaussian) (mehlerMomentumLinearSymbol (momentumFunctional p)) := by
  rw [mehlerDirectionalElement,map_add,map_smul]
  change c0Product (0*positionGaussian) momentumGaussian +
    Complex.I • c0Product (positionGaussian*positionGaussian) (mehlerMomentumLinearSymbol (momentumFunctional p)) = _
  rw [zero_mul]
  have h : c0Product (0 : C₀(E,ℂ)) momentumGaussian=0 := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change (0:ℂ)*momentumGaussian x.2=0
    rw [zero_mul]
  rw [h,zero_add]

theorem mehlerMomentumPath_operator (t : Time) :
    frequencyOp (mehlerMomentumPath (E:=E) t) t =
      multiplier (gaussianBounded (heatMomentumWidth t) (heatMomentumWidth_pos t).le) := by
  change multiplier (scaleFunction (gaussianC0 (E:=E) (heatMomentumRatio t)
    (heatMomentumRatio_pos t)).toBCF t)=_
  rw [scaleFunction_gaussianC0]
  have key : ∀ (b : ℝ) (hb : 0≤b), b=heatMomentumWidth t →
      multiplier (gaussianBounded (E:=E) b hb)=
        multiplier (gaussianBounded (heatMomentumWidth t) (heatMomentumWidth_pos t).le) := by
    rintro b hb rfl
    rfl
  exact key _ _ (div_mul_cancel₀ _ (pow_ne_zero 2 (time_ne_zero t)))

theorem mehlerMomentumLinearPath_operator (L : E →L[ℝ] ℝ) (t : Time) :
    frequencyOp (mehlerMomentumLinearPath L t) t =
      (↑(t:ℝ) : ℂ) • multiplier (linearGaussianC0 L (heatMomentumWidth t) (heatMomentumWidth_pos t)).toBCF := by
  change multiplier (scaleFunction (linearGaussianC0 L (heatMomentumRatio t)
    (heatMomentumRatio_pos t)).toBCF t)=_
  rw [scaleFunction_linearGaussianC0 L _ _ (heatMomentumRatio_pos t) (time_ne_zero t),multiplier_smul]
  have key : ∀ (b : ℝ) (hb : 0<b), b=heatMomentumWidth t →
      multiplier (linearGaussianC0 L b hb).toBCF=
        multiplier (linearGaussianC0 L (heatMomentumWidth t) (heatMomentumWidth_pos t)).toBCF := by
    rintro b hb rfl
    rfl
  exact congrArg ((↑(t:ℝ) : ℂ) • ·) (key _ _ (div_mul_cancel₀ _ (pow_ne_zero 2 (time_ne_zero t))))

theorem mehlerDirectionalElement_positive (p : E) (t : Time) :
    evaluationTime t (mehlerDirectionalElement p)=
      (↑(t:ℝ) : ℂ) • gaussianSandwichDerivative p (heatPositionWidth t) (heatMomentumWidth t)
        (heatPositionWidth_pos t) (heatMomentumWidth_pos t) := by
  let f := gaussianBounded (E:=E) (heatPositionWidth t) (heatPositionWidth_pos t).le
  let g := gaussianBounded (E:=E) (heatMomentumWidth t) (heatMomentumWidth_pos t).le
  let u := (linearGaussianC0 (innerSL ℝ p) (heatPositionWidth t) (heatPositionWidth_pos t)).toBCF
  let v := (linearGaussianC0 (momentumFunctional p) (heatMomentumWidth t) (heatMomentumWidth_pos t)).toBCF
  let M := mulOp f
  let P := multiplier g
  have hf : (mehlerPositionPath (E:=E) t).toBCF=f :=
    gaussianC0_toBCF (heatPositionWidth t) (heatPositionWidth_pos t)
  have hc : (mehlerCorrectionPath p t).toBCF=mehlerCorrectionCoefficient t • u := rfl
  have hv := mehlerMomentumLinearPath_operator (momentumFunctional p) t
  change frequencyOp (mehlerMomentumLinearPath (momentumFunctional p) t) t=(↑(t:ℝ):ℂ) • multiplier v at hv
  have hp : frequencyOp (mehlerMomentumPath (E:=E) t) t=P := mehlerMomentumPath_operator t
  rw [mehlerDirectionalElement,map_add,map_smul]
  change mulOp (mehlerCorrectionPath p t).toBCF*frequencyOp (mehlerMomentumPath (E:=E) t) t*
      mulOp (mehlerPositionPath t).toBCF+Complex.I •
        (mulOp (mehlerPositionPath t).toBCF*frequencyOp (mehlerMomentumLinearPath (momentumFunctional p) t) t*
          mulOp (mehlerPositionPath t).toBCF) = _
  rw [hf,hp,hc,hv,mulOp_smul]
  change (mehlerCorrectionCoefficient t • mulOp u)*P*M+
    Complex.I • (M*((↑(t:ℝ):ℂ) • multiplier v)*M) =
      (↑(t:ℝ):ℂ) • ((mulOp ((↑(-2*heatPositionWidth t):ℂ) • u)*P+
        M*multiplier (Complex.I • v))*M)
  rw [mulOp_smul,multiplier_smul]
  simp only [smul_mul_assoc,mul_smul_comm,add_mul,mehlerCorrectionCoefficient,Complex.ofReal_mul]
  module

end Bost.Amenable.HigsonKasparov
