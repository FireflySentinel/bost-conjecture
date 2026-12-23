module

public import Bost.Amenable.HigsonKasparovDeformationC0Product
public import Bost.Amenable.HigsonKasparovDeformationUpper
public import Bost.Amenable.HigsonKasparovDeformationLower

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Set ContinuousLinearMap FourierTransform
open scoped ENNReal ZeroAtInfty BoundedContinuousFunction SchwartzMap FourierTransform ContDiff

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]

def c0FiniteSymbol (f g : I → C₀(E,ℂ)) : C₀(E × E,ℂ) :=
  ∑ i, c0Product (f i) (g i)

def quantizeFinite (f g : I → C₀(E,ℂ)) (a : ℝ) : L2 E →L[ℂ] L2 E :=
  ∑ i, quantizeElementary (f i) (g i) a

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem c0FiniteSymbol_apply (f g : I → C₀(E,ℂ)) (x p : E) :
    c0FiniteSymbol f g (x,p)=∑ i, f i x*g i p := by
  let ev : C₀(E × E,ℂ) →+ ℂ := ⟨⟨fun u => u (x,p),rfl⟩,fun _ _ => rfl⟩
  change ev (∑ i, c0Product (f i) (g i))=_
  exact map_sum ev (fun i => c0Product (f i) (g i)) Finset.univ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem c0FiniteSymbol_sub_right (f g h : I → C₀(E,ℂ)) :
    c0FiniteSymbol f g-c0FiniteSymbol f h = c0FiniteSymbol f (fun i => g i-h i) := by
  rw [c0FiniteSymbol,c0FiniteSymbol,c0FiniteSymbol,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (c0Product_sub_right (f i) (g i) (h i)).symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_c0FiniteSymbol_sub (f g h : I → C₀(E,ℂ)) :
    ‖c0FiniteSymbol f g-c0FiniteSymbol f h‖ ≤ ∑ i, ‖f i‖*‖g i-h i‖ := by
  rw [c0FiniteSymbol_sub_right,c0FiniteSymbol]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_c0Product_le _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scaleFunction_sub (g h : E →ᵇ ℂ) (a : ℝ) :
    scaleFunction g a-scaleFunction h a=scaleFunction (g-h) a :=
  BoundedContinuousFunction.ext fun _ => rfl

theorem quantizeElementary_sub_right (f g h : C₀(E,ℂ)) (a : ℝ) :
    quantizeElementary f g a-quantizeElementary f h a=quantizeElementary f (g-h) a := by
  rw [quantizeElementary,quantizeElementary,quantizeElementary,← mul_sub]
  change mulOp f.toBCF*(multiplierCLM (scaleFunction g.toBCF a)-multiplierCLM (scaleFunction h.toBCF a)) = _
  rw [← map_sub,scaleFunction_sub]
  rfl

theorem norm_quantizeFinite_sub (f g h : I → C₀(E,ℂ)) (a : ℝ) :
    ‖quantizeFinite f g a-quantizeFinite f h a‖ ≤ ∑ i, ‖f i‖*‖g i-h i‖ := by
  rw [quantizeFinite,quantizeFinite,← Finset.sum_sub_distrib]
  simp_rw [quantizeElementary_sub_right]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [quantizeElementary]
  exact (norm_mul_le _ _).trans (mul_le_mul (mulOp_norm _)
    ((multiplier_norm _).trans (norm_scaleFunction_le _ _)) (norm_nonneg _) (norm_nonneg _))

theorem finiteSymbol_schwartz (f : I → C₀(E,ℂ)) (g : I → 𝓢(E,ℂ)) (x p : E) :
    finiteSymbol (fun i => (f i).toBCF) (fun i => ((𝓕⁻ (g i) : 𝓢(E,ℂ)) : E → ℂ)) x p =
      c0FiniteSymbol f (fun i => (g i).toZeroAtInfty) (x,p) := by
  rw [finiteSymbol,c0FiniteSymbol_apply]
  apply Finset.sum_congr rfl
  intro i _
  change f i x*𝓕 ((𝓕⁻ (g i) : 𝓢(E,ℂ)) : E→ℂ) p = f i x*g i p
  rw [← show (𝓕 (𝓕⁻ (g i)) : 𝓢(E,ℂ)) p = 𝓕 ((𝓕⁻ (g i) : 𝓢(E,ℂ)) : E→ℂ) p from
    congrFun (SchwartzMap.fourier_coe (𝓕⁻ (g i))) p,fourier_fourierInv_eq]

theorem quantizeFinite_schwartz (f : I → C₀(E,ℂ)) (g : I → 𝓢(E,ℂ)) (a : ℝ) :
    quantizeFinite f (fun i => (g i).toZeroAtInfty) a =
    finiteQuantization (fun i => (f i).toBCF) (fun i => ((𝓕⁻ (g i) : 𝓢(E,ℂ)) : E → ℂ))
      (fun i => (𝓕⁻ (g i) : 𝓢(E,ℂ)).continuous) (fun i => (𝓕⁻ (g i) : 𝓢(E,ℂ)).integrable) a := by
  rw [quantizeFinite,finiteQuantization]
  apply Finset.sum_congr rfl
  intro i _
  rw [quantizeElementary,convolutionOp_eq_multiplier]
  apply congrArg (fun b : E →ᵇ ℂ => mulOp (f i).toBCF*multiplier b)
  apply BoundedContinuousFunction.ext
  intro p
  rw [scaleFunction_apply,convolutionSymbol_apply,convolutionSymbol_fourier]
  change g i (a • p) = 𝓕 ((𝓕⁻ (g i) : 𝓢(E,ℂ)) : E→ℂ) (a • p)
  rw [← show (𝓕 (𝓕⁻ (g i)) : 𝓢(E,ℂ)) (a • p) = 𝓕 ((𝓕⁻ (g i) : 𝓢(E,ℂ)) : E→ℂ) (a • p) from
    congrFun (SchwartzMap.fourier_coe (𝓕⁻ (g i))) (a • p),fourier_fourierInv_eq]

theorem quantizeFinite_schwartz_tendsto_norm (f : I → C₀(E,ℂ)) (g : I → 𝓢(E,ℂ)) :
    Tendsto (fun a : ℝ => ‖quantizeFinite f (fun i => (g i).toZeroAtInfty) a‖)
      (𝓝[{0}ᶜ] 0) (𝓝 ‖c0FiniteSymbol f (fun i => (g i).toZeroAtInfty)‖) := by
  let F := fun i => (f i).toBCF
  let k := fun i => ((𝓕⁻ (g i) : 𝓢(E,ℂ)) : E→ℂ)
  let hk := fun i => (𝓕⁻ (g i) : 𝓢(E,ℂ)).continuous
  let hki (i : I) : Integrable (k i) (volume : Measure E) :=
    (𝓕⁻ (g i) : 𝓢(E,ℂ)).integrable
  let S := c0FiniteSymbol f (fun i => (g i).toZeroAtInfty)
  let Q := finiteQuantization F k hk hki
  have hS (x p : E) : finiteSymbol F k x p = S (x,p) := finiteSymbol_schwartz f g x p
  have hQ (a : ℝ) : quantizeFinite f (fun i => (g i).toZeroAtInfty) a = Q a := quantizeFinite_schwartz f g a
  simp_rw [hQ]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu := finiteQuantization_upper F k hk hki (fun i => ZeroAtInftyContinuousMap.uniformContinuous (f i))
    ‖S‖ (norm_nonneg _) (fun x p => (congrArg norm (hS x p)).trans_le (S.toBCF.norm_coe_le_norm _))
    (ε/2) (half_pos hε)
  have hu' : ∀ᶠ a : ℝ in 𝓝[{0}ᶜ] 0, ‖Q a‖ ≤ ‖S‖+ε/2 :=
    hu.filter_mono nhdsWithin_le_nhds
  by_cases hzero : ‖S‖ ≤ ε/2
  · filter_upwards [hu'] with a ha
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [norm_nonneg (Q a)]
  · have hpos : 0 < ‖S‖-ε/2 := sub_pos.mpr (lt_of_not_ge hzero)
    have hex : ∃ z : E × E, ‖S‖-ε/2 < ‖S z‖ := by
      by_contra! h
      have hh := (BoundedContinuousFunction.norm_le (f:=S.toBCF) hpos.le).mpr h
      change ‖S‖ ≤ ‖S‖-ε/2 at hh
      linarith
    obtain ⟨z,hz⟩ := hex
    have hl := finiteQuantization_lower F k hk hki z.1 z.2 (ε/2) (half_pos hε)
    filter_upwards [hu',hl] with a ha ha'
    rw [hS] at ha'
    change ‖S z‖-ε/2 ≤ ‖Q a‖ at ha'
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith

omit [MeasurableSpace E] [BorelSpace E] in
theorem exists_schwartz_approx_c0 (g : C₀(E,ℂ)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ u : 𝓢(E,ℂ), ‖g-u.toZeroAtInfty‖ ≤ δ := by
  obtain ⟨h,hc,hs,hn⟩ := c0_approx_smooth g δ hδ
  let u : 𝓢(E,ℂ) := hc.toSchwartzMap hs
  exact ⟨u,hn⟩

theorem quantizeFinite_tendsto_norm (f g : I → C₀(E,ℂ)) :
    Tendsto (fun a : ℝ => ‖quantizeFinite f g a‖) (𝓝[{0}ᶜ] 0) (𝓝 ‖c0FiniteSymbol f g‖) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := ∑ i, ‖f i‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let δ := ε/(4*(R+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  choose g' hg' using fun i => exists_schwartz_approx_c0 (g i) δ hδ
  let h (i : I) := (g' i).toZeroAtInfty
  have hbound : ∑ i, ‖f i‖*‖g i-h i‖ ≤ ε/4 := by
    calc
      _ ≤ ∑ i, ‖f i‖*δ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg' i) (norm_nonneg _)
      _ = R*δ := (Finset.sum_mul _ _ _).symm
      _ ≤ ε/4 := by
        dsimp [δ]
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        nlinarith
  have hS := (norm_c0FiniteSymbol_sub f g h).trans hbound
  have hQ (a : ℝ) := (norm_quantizeFinite_sub f g h a).trans hbound
  have ht := quantizeFinite_schwartz_tendsto_norm f g'
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε)] with a ha
  have h₁ := (abs_norm_sub_norm_le (quantizeFinite f g a) (quantizeFinite f h a)).trans (hQ a)
  have h₂ := (abs_norm_sub_norm_le (c0FiniteSymbol f h) (c0FiniteSymbol f g)).trans
    ((norm_sub_rev (c0FiniteSymbol f h) (c0FiniteSymbol f g)).le.trans hS)
  rw [Real.dist_eq] at ha ⊢
  calc
    _ ≤ |‖quantizeFinite f g a‖-‖quantizeFinite f h a‖| +
        |‖quantizeFinite f h a‖-‖c0FiniteSymbol f h‖| +
        |‖c0FiniteSymbol f h‖-‖c0FiniteSymbol f g‖| := by
      have he : ‖quantizeFinite f g a‖-‖c0FiniteSymbol f g‖ =
        (‖quantizeFinite f g a‖-‖quantizeFinite f h a‖)+(‖quantizeFinite f h a‖-‖c0FiniteSymbol f h‖)+
          (‖c0FiniteSymbol f h‖-‖c0FiniteSymbol f g‖) := by ring
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

end Bost.Amenable.HigsonKasparov.Deformation
