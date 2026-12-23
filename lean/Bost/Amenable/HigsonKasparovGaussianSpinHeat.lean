module

public import Bost.Amenable.HigsonKasparovGaussianField
public import Bost.Amenable.HigsonKasparovDeformationStage

@[expose] public noncomputable section

open Filter Set Topology MeasureTheory ContinuousLinearMap Bost.Analytic
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def heatTimeWeight (k : ℝ) (t : Time) : ℂ := (Real.exp (k*(t:ℝ)) : ℂ)

theorem norm_heatTimeWeight_le (k : ℝ) (t : Time) : ‖heatTimeWeight k t‖ ≤ Real.exp |k| := by
  rw [heatTimeWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans (by
    rw [abs_mul,abs_of_pos t.property.1]
    exact mul_le_of_le_one_right (abs_nonneg _) t.property.2)

theorem heatTimeWeight_tendsto (k : ℝ) : Tendsto (heatTimeWeight k) zeroFilter (𝓝 1) := by
  have h := (time_tendsto_zero.const_mul k).rexp
  change Tendsto (fun t : Time => (Real.exp (k*(t:ℝ)) : ℂ)) zeroFilter (𝓝 1)
  have h' := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  simpa only [mul_zero,Real.exp_zero,Complex.ofReal_one,Function.comp_def] using h'

def weightedDeformationField (x : DeformationAlgebra E) (k : ℝ) : Time →ᵇ Operators E :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t => heatTimeWeight k t • x.val.2 t,
      (show Continuous (heatTimeWeight k) by
        unfold heatTimeWeight
        fun_prop).smul x.val.2.continuous⟩
    (2*(Real.exp |k| *‖x.val.2‖)) fun t s => by
      rw [dist_eq_norm,two_mul]
      have h (a : Time) : ‖heatTimeWeight k a • x.val.2 a‖≤Real.exp |k| *‖x.val.2‖ :=
        (norm_smul _ _).trans_le (mul_le_mul (norm_heatTimeWeight_le k a) (x.val.2.norm_coe_le_norm a)
          (norm_nonneg _) (Real.exp_pos _).le)
      exact (norm_sub_le _ _).trans (add_le_add (h t) (h s))

def weightedDeformationSection (x : DeformationAlgebra E) (k : ℝ) : Section E :=
  (x.val.1,weightedDeformationField x k)

theorem weightedDeformationSection_mem (x : DeformationAlgebra E) (k : ℝ) :
    weightedDeformationSection x k ∈ deformationAlgebra := by
  let d : Section E := (0,weightedDeformationField x k-x.val.2)
  have hd (t : Time) : d.2 t=heatTimeWeight k t • x.val.2 t-x.val.2 t := by
    change weightedDeformationField x k t-x.val.2 t=_
    rw [weightedDeformationField,BoundedContinuousFunction.mkOfBound_coe]
    rfl
  have hv : d ∈ vanishingSections := by
    refine ⟨rfl,?_⟩
    change Tendsto (fun t : Time => d.2 t) zeroFilter (𝓝 0)
    simp only [hd]
    apply squeeze_zero_norm (a:=fun t => ‖heatTimeWeight k t-1‖*‖x.val.2‖)
    · intro t
      rw [show heatTimeWeight k t • x.val.2 t-x.val.2 t =
        (heatTimeWeight k t-1) • x.val.2 t by module,norm_smul]
      exact mul_le_mul_of_nonneg_left (x.val.2.norm_coe_le_norm t) (norm_nonneg _)
    · simpa only [sub_self,norm_zero,zero_mul] using
        (((heatTimeWeight_tendsto k).sub (tendsto_const_nhds (x:=(1:ℂ)))).norm.mul_const ‖x.val.2‖)
  have hcomp (t : Time) : IsCompactOperator (d.2 t) := by
    rw [hd]
    have h := deformation_compact x.property t
    exact (h.smul (heatTimeWeight k t)).sub h
  have h := (deformationAlgebra (E:=E)).add_mem (vanishing_in_deformation _ hv hcomp) x.property
  have e : d+x.val=weightedDeformationSection x k :=
    Prod.ext (ZeroAtInftyContinuousMap.ext fun _ => zero_add _)
      (BoundedContinuousFunction.ext fun _ => sub_add_cancel _ _)
  exact (congrArg (· ∈ deformationAlgebra) e).mp h

def weightedDeformationElement (x : DeformationAlgebra E) (k : ℝ) : DeformationAlgebra E :=
  ⟨weightedDeformationSection x k,weightedDeformationSection_mem x k⟩

theorem weightedDeformationElement_zero (x : DeformationAlgebra E) (k : ℝ) :
    evaluationZero (weightedDeformationElement x k)=evaluationZero x := rfl

theorem weightedDeformationElement_positive (x : DeformationAlgebra E) (k : ℝ) (t : Time) :
    evaluationTime t (weightedDeformationElement x k)=heatTimeWeight k t • evaluationTime t x := by
  change weightedDeformationField x k t=heatTimeWeight k t • x.val.2 t
  rw [weightedDeformationField,BoundedContinuousFunction.mkOfBound_coe]
  rfl

def weightedMehlerElement (k : ℝ) : DeformationAlgebra E :=
  weightedDeformationElement ⟨mehlerSection,mehlerSection_in_deformation⟩ k

theorem weightedMehlerElement_zero (k : ℝ) :
    evaluationZero (weightedMehlerElement (E:=E) k)=(mehlerSection (E:=E)).1 := rfl

theorem weightedMehlerElement_positive (k : ℝ) (t : Time) :
    evaluationTime t (weightedMehlerElement (E:=E) k)=heatTimeWeight k t • mehlerField t :=
  weightedDeformationElement_positive ⟨mehlerSection,mehlerSection_in_deformation⟩ k t

local instance spinHeatDeformationOrder (m : ℕ) : PartialOrder (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrder _

local instance spinHeatDeformationStarOrder (m : ℕ) : StarOrderedRing (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrderedRing _

def spinHeatMatrix (m : ℕ) :
    CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) (DeformationAlgebra (RealVec m)) :=
  CStarMatrix.ofMatrix (Matrix.diagonal fun i => weightedMehlerElement ((m:ℝ)-2*i.card))

def suspendedSpinHeat (m : ℕ) : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m) :=
  scalarCoefficientSection (gaussianC0 (E:=ℝ) 1 zero_lt_one) (spinHeatMatrix m)

end Bost.Amenable.HigsonKasparov
