module

public import Bost.Amenable.HigsonKasparovGaussianOddSymbols
public import Bost.Amenable.HigsonKasparovDeformationSandwichField
public import Bost.Amenable.HigsonKasparovDeformationKernel

@[expose] public noncomputable section

open Filter Set Topology Metric ContinuousLinearMap MeasureTheory
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation

theorem exists_norm_bound_time {B : Type*} [NormedAddCommGroup B] (f : Time → B)
    (hc : Continuous f) (f₀ : B) (h : Tendsto f zeroFilter (𝓝 f₀)) : ∃ R : ℝ, ∀ t, ‖f t‖≤R := by
  have hnear : ∀ᶠ t in zeroFilter, ‖f t‖ < ‖f₀‖+1 :=
    h.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ,hδ,hδnear⟩ := eventually_near_zero hnear
  let K := Icc δ (1:ℝ)
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let j (t : K) : Time := ⟨t,hδ.trans_le t.property.1,t.property.2⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  obtain ⟨C,hC⟩ := (isCompact_range (hc.comp hj)).isBounded.exists_norm_le
  refine ⟨max (‖f₀‖+1) C,fun t => ?_⟩
  by_cases ht : (t:ℝ)<δ
  · exact (hδnear t ht).le.trans (le_max_left _ _)
  · exact (hC (f t) ⟨⟨t,le_of_not_gt ht,t.property.2⟩,rfl⟩).trans (le_max_right _ _)

def boundedTimeField {B : Type*} [NormedAddCommGroup B] (f : Time → B)
    (hc : Continuous f) (f₀ : B) (h : Tendsto f zeroFilter (𝓝 f₀)) : Time →ᵇ B :=
  let R := Classical.choose (exists_norm_bound_time f hc f₀ h)
  have hR := Classical.choose_spec (exists_norm_bound_time f hc f₀ h)
  BoundedContinuousFunction.mkOfBound ⟨f,hc⟩ (2*R) (fun t s => by
    rw [dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hR t) (hR s)))

theorem boundedTimeField_apply {B : Type*} [NormedAddCommGroup B] (f : Time → B)
    (hc : Continuous f) (f₀ : B) (h : Tendsto f zeroFilter (𝓝 f₀)) (t : Time) :
    boundedTimeField f hc f₀ h t=f t := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem gaussianC0_as_scale (b : ℝ) (hb : 0<b) :
    (gaussianC0 (E:=E) b hb).toBCF=scaleFunction (gaussianC0 1 zero_lt_one).toBCF (Real.sqrt b) := by
  rw [gaussianC0_toBCF,scaleFunction_gaussianC0]
  congr 1
  rw [one_mul,Real.sq_sqrt hb.le]

theorem gaussianC0_tendsto {X : Type*} {l : Filter X} (b : X → ℝ) (hb : ∀ x, 0<b x)
    (b₀ : ℝ) (hb₀ : 0<b₀) (h : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun t => gaussianC0 (E:=E) (b t) (hb t)) l (𝓝 (gaussianC0 b₀ hb₀)) := by
  apply (ZeroAtInftyContinuousMap.isometry_toBCF (α:=E) (β:=ℂ)).isEmbedding.tendsto_nhds_iff.mpr
  change Tendsto (fun t => (gaussianC0 (E:=E) (b t) (hb t)).toBCF) l (𝓝 (gaussianC0 b₀ hb₀).toBCF)
  refine Tendsto.congr (fun t => (gaussianC0_as_scale (b t) (hb t)).symm) ?_
  rw [gaussianC0_as_scale b₀ hb₀]
  exact (continuousAt_scaleFunction (gaussianC0 1 zero_lt_one) (Real.sqrt b₀)
    (Real.sqrt_pos.mpr hb₀).ne').tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp h)

def gaussianSymbolPath (b : Time → ℝ) (hb : ∀ t, 0<b t) (b₀ : ℝ) (hb₀ : 0<b₀)
    (hc : Continuous b) (h : Tendsto b zeroFilter (𝓝 b₀)) : SymbolPath E :=
  boundedTimeField (fun t => gaussianC0 (b t) (hb t))
    (continuous_iff_continuousAt.mpr (fun t => gaussianC0_tendsto b hb (b t) (hb t) hc.continuousAt))
    (gaussianC0 b₀ hb₀) (gaussianC0_tendsto b hb b₀ hb₀ h)

theorem linearGaussianC0_tendsto {X : Type*} {l : Filter X} (L : E →L[ℝ] ℝ) (b : X → ℝ)
    (hb : ∀ x, 0<b x) (b₀ : ℝ) (hb₀ : 0<b₀) (h : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun t => linearGaussianC0 L (b t) (hb t)) l (𝓝 (linearGaussianC0 L b₀ hb₀)) :=
  (ZeroAtInftyContinuousMap.isometry_toBCF (α:=E) (β:=ℂ)).isEmbedding.tendsto_nhds_iff.mpr
    (tendsto_linearGaussianC0 L hb hb₀ h)

def linearGaussianSymbolPath (L : E →L[ℝ] ℝ) (b : Time → ℝ) (hb : ∀ t, 0<b t)
    (b₀ : ℝ) (hb₀ : 0<b₀) (hc : Continuous b) (h : Tendsto b zeroFilter (𝓝 b₀)) : SymbolPath E :=
  boundedTimeField (fun t => linearGaussianC0 L (b t) (hb t))
    (continuous_iff_continuousAt.mpr (fun t => linearGaussianC0_tendsto L b hb (b t) (hb t) hc.continuousAt))
    (linearGaussianC0 L b₀ hb₀) (linearGaussianC0_tendsto L b hb b₀ hb₀ h)

def heatMomentumRatio (t : Time) : ℝ := heatMomentumWidth t/(t:ℝ)^2

theorem heatMomentumRatio_pos (t : Time) : 0<heatMomentumRatio t :=
  div_pos (heatMomentumWidth_pos t) (sq_pos_of_ne_zero (time_ne_zero t))

theorem continuous_heatMomentumRatio : Continuous heatMomentumRatio :=
  continuous_heatMomentumWidth.div (continuous_subtype_val.pow 2) (fun t => pow_ne_zero _ (time_ne_zero t))

def mehlerPositionPath : SymbolPath E :=
  gaussianSymbolPath heatPositionWidth heatPositionWidth_pos (1/2) (by norm_num)
    continuous_heatPositionWidth mehlerPositionWidth_tendsto

def mehlerMomentumPath : SymbolPath E :=
  gaussianSymbolPath heatMomentumRatio heatMomentumRatio_pos (4*Real.pi^2) (by positivity)
    continuous_heatMomentumRatio mehlerMomentumWidth_div_sq_tendsto

def mehlerPositionLinearPath (L : E →L[ℝ] ℝ) : SymbolPath E :=
  linearGaussianSymbolPath L heatPositionWidth heatPositionWidth_pos (1/2) (by norm_num)
    continuous_heatPositionWidth mehlerPositionWidth_tendsto

def mehlerMomentumLinearPath (L : E →L[ℝ] ℝ) : SymbolPath E :=
  linearGaussianSymbolPath L heatMomentumRatio heatMomentumRatio_pos (4*Real.pi^2) (by positivity)
    continuous_heatMomentumRatio mehlerMomentumWidth_div_sq_tendsto

end Bost.Amenable.HigsonKasparov
