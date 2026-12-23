module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarRegularMultiplier
public import Bost.LocallyCompact.RegularBanachPair
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped CStarAlgebra

namespace Bost.LocallyCompact

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {α : IsometricAction ℂ G A} [α.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [SFinite μ]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


theorem tendsto_haarCoefficientLeftApproximateUnit (a : HaarCrossedProduct α μ) :
    Tendsto (fun e : A => leftMultiplierL1 μ (ContinuousLinearMap.mul ℂ A e) a)
      (CStarAlgebra.approximateUnit A) (nhds a) := by
  let h := CStarAlgebra.increasingApproximateUnit A
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/4
  have hη : 0 < η := by positivity
  obtain ⟨v,hvS,hvclose,hv,hvI⟩ := a.integrable.exists_hasCompactSupport_integral_sub_le hη
  let K := tsupport v
  let δ := η / (μ.real K + 1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hK : IsCompact K := hvS
  have hI : Integrable (K.indicator fun _ => δ) μ :=
    (integrableOn_const (C := δ) (hK.measure_lt_top (μ := μ)).ne).integrable_indicator hK.isClosed.measurableSet
  filter_upwards [h.eventually_norm,Bost.Analytic.BanachPair.eventually_uniformApproximateUnit_left
    h.toIsApproximateUnit h.eventually_norm (hK.image hv) hδ] with e he heK
  let b := leftMultiplierL1 μ (ContinuousLinearMap.mul ℂ A e) a
  have hb : (b : G → A)=ᵐ[μ] fun g => e*a g :=
    HaarCrossedProduct.coe_ofIntegrable _ _
  change dist b a < ε
  rw [dist_eq_norm,HaarCrossedProduct.norm_eq]
  have hNorm : (fun g => ‖(b-a : HaarCrossedProduct α μ) g‖)=ᵐ[μ]
      fun g => ‖e*a g-a g‖ := by
    filter_upwards [hb,Lp.coeFn_sub (b : Lp A 1 μ) (a : Lp A 1 μ)] with g hg hg'
    change (b-a : HaarCrossedProduct α μ) g=b g-a g at hg'
    rw [hg',hg]
  rw [integral_congr_ae hNorm]
  have hpt (g : G) : ‖e*v g-v g‖ ≤ K.indicator (fun _ => δ) g := by
    by_cases hg : g ∈ K
    · rw [indicator_of_mem hg]
      exact (heK _ ⟨g,hg,rfl⟩).le
    · rw [indicator_of_notMem hg,image_eq_zero_of_notMem_tsupport hg,mul_zero,sub_self,norm_zero]
  have hpoint (g : G) : ‖e*a g-a g‖ ≤ K.indicator (fun _ => δ) g+2*‖a g-v g‖ := by
    have hd : e*a g-a g=(e*v g-v g)+(e*(a g-v g)-(a g-v g)) := by noncomm_ring
    rw [hd]
    refine (norm_add_le _ _).trans (add_le_add (hpt g) ((norm_sub_le _ _).trans ?_))
    rw [two_mul]
    exact add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he)) le_rfl
  have hdiff : Integrable (fun g => 2*‖a g-v g‖) μ := (a.integrable.sub hvI).norm.const_mul (2 : ℝ)
  have hE := ((ContinuousLinearMap.mul ℂ A e).integrable_comp a.integrable).sub a.integrable
  have hBound : (∫ g, K.indicator (fun _ => δ) g ∂μ) ≤ η := by
    rw [integral_indicator hK.isClosed.measurableSet,setIntegral_const]
    change μ.real K * δ ≤ η
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq (by
      dsimp [δ]
      field_simp [ne_of_gt (show 0 < μ.real K + 1 by positivity)])
  calc
    _ ≤ ∫ g, K.indicator (fun _ => δ) g+2*‖a g-v g‖ ∂μ :=
      integral_mono hE.norm (hI.add hdiff) hpoint
    _ ≤ η+2*η := by
      rw [integral_add hI hdiff,integral_const_mul]
      exact add_le_add hBound (mul_le_mul_of_nonneg_left hvclose (by norm_num))
    _ < _ := by dsimp [η]; linarith

end Bost.LocallyCompact
