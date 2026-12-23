module

public import Bost.Amenable.HigsonKasparovDeformationC0Norm

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Set ContinuousLinearMap FourierTransform
open scoped ENNReal ZeroAtInfty BoundedContinuousFunction SchwartzMap FourierTransform ContDiff

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def frequencyOp (g : C₀(E,ℂ)) (a : ℝ) : L2 E →L[ℂ] L2 E :=
  multiplier (scaleFunction g.toBCF a)

theorem norm_frequencyOp (g : C₀(E,ℂ)) (a : ℝ) : ‖frequencyOp g a‖ ≤ ‖g‖ :=
  (multiplier_norm _).trans (norm_scaleFunction_le _ _)

theorem frequencyOp_sub (g h : C₀(E,ℂ)) (a : ℝ) :
    frequencyOp g a-frequencyOp h a=frequencyOp (g-h) a := by
  change multiplierCLM (scaleFunction g.toBCF a)-multiplierCLM (scaleFunction h.toBCF a)=
    multiplierCLM (scaleFunction (g.toBCF-h.toBCF) a)
  rw [← map_sub,scaleFunction_sub]

theorem frequencyOp_mul (g h : C₀(E,ℂ)) (a : ℝ) :
    frequencyOp (g*h) a=frequencyOp g a*frequencyOp h a := by
  have hmul : scaleFunction (g*h).toBCF a =
      scaleFunction g.toBCF a*scaleFunction h.toBCF a :=
    BoundedContinuousFunction.ext fun _ => rfl
  unfold frequencyOp
  rw [hmul,multiplier_mul]

theorem frequencyOp_star (g : C₀(E,ℂ)) (a : ℝ) :
    frequencyOp (star g) a=star (frequencyOp g a) := by
  have hstar : scaleFunction (star g).toBCF a = star (scaleFunction g.toBCF a) :=
    BoundedContinuousFunction.ext fun _ => rfl
  unfold frequencyOp
  rw [hstar,multiplier_star]

theorem frequencyOp_schwartz (g : 𝓢(E,ℂ)) (a : ℝ) :
    frequencyOp g.toZeroAtInfty a =
      convolutionOp ((𝓕⁻ g : 𝓢(E,ℂ)) : E → ℂ)
        (𝓕⁻ g : 𝓢(E,ℂ)).continuous (𝓕⁻ g : 𝓢(E,ℂ)).integrable a := by
  rw [frequencyOp,convolutionOp_eq_multiplier]
  congr 1
  apply BoundedContinuousFunction.ext
  intro p
  rw [scaleFunction_apply,convolutionSymbol_apply,convolutionSymbol_fourier]
  change g (a • p) = 𝓕 ((𝓕⁻ g : 𝓢(E,ℂ)) : E → ℂ) (a • p)
  rw [← show (𝓕 (𝓕⁻ g) : 𝓢(E,ℂ)) (a • p) =
    𝓕 ((𝓕⁻ g : 𝓢(E,ℂ)) : E→ℂ) (a • p) from
      congrFun (SchwartzMap.fourier_coe (𝓕⁻ g)) (a • p),fourier_fourierInv_eq]

def frequencyCommutator (f g : C₀(E,ℂ)) (a : ℝ) : L2 E →L[ℂ] L2 E :=
  frequencyOp g a*mulOp f.toBCF-mulOp f.toBCF*frequencyOp g a

theorem frequencyCommutator_sub (f g h : C₀(E,ℂ)) (a : ℝ) :
    frequencyCommutator f g a-frequencyCommutator f h a=frequencyCommutator f (g-h) a := by
  unfold frequencyCommutator
  rw [← frequencyOp_sub g h a,sub_mul,mul_sub]
  abel

theorem norm_frequencyCommutator (f g : C₀(E,ℂ)) (a : ℝ) :
    ‖frequencyCommutator f g a‖ ≤ 2*‖f‖*‖g‖ := by
  unfold frequencyCommutator
  have hf : ‖mulOp f.toBCF‖ ≤ ‖f‖ := mulOp_norm _
  have hg := norm_frequencyOp g a
  calc
    _ ≤ ‖frequencyOp g a*mulOp f.toBCF‖+‖mulOp f.toBCF*frequencyOp g a‖ := norm_sub_le _ _
    _ ≤ ‖frequencyOp g a‖*‖mulOp f.toBCF‖+‖mulOp f.toBCF‖*‖frequencyOp g a‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖g‖*‖f‖+‖f‖*‖g‖ :=
      add_le_add (mul_le_mul hg hf (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul hf hg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem frequencyCommutator_schwartz_tendsto (f : C₀(E,ℂ)) (g : 𝓢(E,ℂ)) :
    Tendsto (frequencyCommutator f g.toZeroAtInfty) (𝓝 0) (𝓝 0) := by
  change Tendsto (fun a : ℝ => frequencyCommutator f g.toZeroAtInfty a) (𝓝 0) (𝓝 0)
  simp only [frequencyCommutator,frequencyOp_schwartz]
  exact convolution_commutator_tendsto ((𝓕⁻ g : 𝓢(E,ℂ)) : E → ℂ)
    (𝓕⁻ g : 𝓢(E,ℂ)).continuous (𝓕⁻ g : 𝓢(E,ℂ)).integrable f.toBCF
    (ZeroAtInftyContinuousMap.uniformContinuous f)

theorem frequencyCommutator_tendsto (f g : C₀(E,ℂ)) :
    Tendsto (frequencyCommutator f g) (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(4*(‖f‖+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨u,hu⟩ := exists_schwartz_approx_c0 g δ hδ
  have hbound (a : ℝ) :
      ‖frequencyCommutator f g a-frequencyCommutator f u.toZeroAtInfty a‖ ≤ ε/2 := by
    rw [frequencyCommutator_sub]
    apply (norm_frequencyCommutator _ _ _).trans
    apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
    dsimp [δ]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg f]
  filter_upwards [Metric.tendsto_nhds.mp (frequencyCommutator_schwartz_tendsto f u)
    (ε/2) (half_pos hε)] with a ha
  rw [dist_zero_right] at ha ⊢
  calc
    _ ≤ ‖frequencyCommutator f g a-frequencyCommutator f u.toZeroAtInfty a‖+
        ‖frequencyCommutator f u.toZeroAtInfty a‖ := norm_le_norm_sub_add _ _
    _ < ε/2+ε/2 := add_lt_add_of_le_of_lt (hbound _) ha
    _ = ε := by ring

theorem quantizeElementary_mul_defect (f g h i : C₀(E,ℂ)) (a : ℝ) :
    quantizeElementary f g a*quantizeElementary h i a-quantizeElementary (f*h) (g*i) a =
      mulOp f.toBCF*frequencyCommutator h g a*frequencyOp i a := by
  change (mulOp f.toBCF*frequencyOp g a)*(mulOp h.toBCF*frequencyOp i a)-
    mulOp (f*h).toBCF*frequencyOp (g*i) a = _
  have he : (f*h).toBCF=f.toBCF*h.toBCF := BoundedContinuousFunction.ext fun _ => rfl
  rw [he,mulOp_mul,
    frequencyOp_mul,frequencyCommutator,mul_sub,sub_mul]
  noncomm_ring

theorem quantizeElementary_mul_tendsto (f g h i : C₀(E,ℂ)) :
    Tendsto (fun a : ℝ => quantizeElementary f g a*quantizeElementary h i a-
      quantizeElementary (f*h) (g*i) a) (𝓝 0) (𝓝 0) := by
  simp only [quantizeElementary_mul_defect]
  apply squeeze_zero_norm (a:=fun a => ‖f‖*‖frequencyCommutator h g a‖*‖i‖)
  · intro a
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (mulOp_norm _) (norm_nonneg _)))
      (norm_frequencyOp i a) (norm_nonneg _) (by positivity))
  · have hs := ((frequencyCommutator_tendsto h g).norm.const_mul ‖f‖).mul_const ‖i‖
    simpa only [norm_zero,mul_zero,zero_mul] using hs

theorem quantizeElementary_star_defect (f g : C₀(E,ℂ)) (a : ℝ) :
    star (quantizeElementary f g a)-quantizeElementary (star f) (star g) a =
      frequencyCommutator (star f) (star g) a := by
  change star (mulOp f.toBCF*frequencyOp g a)-mulOp (star f).toBCF*frequencyOp (star g) a=_
  have he : (star f).toBCF=star f.toBCF := BoundedContinuousFunction.ext fun _ => rfl
  rw [star_mul,← frequencyOp_star,← mulOp_star,← he,frequencyCommutator]

theorem quantizeElementary_star_tendsto (f g : C₀(E,ℂ)) :
    Tendsto (fun a : ℝ => star (quantizeElementary f g a)-
      quantizeElementary (star f) (star g) a) (𝓝 0) (𝓝 0) := by
  simp only [quantizeElementary_star_defect]
  exact frequencyCommutator_tendsto (star f) (star g)

end Bost.Amenable.HigsonKasparov.Deformation
