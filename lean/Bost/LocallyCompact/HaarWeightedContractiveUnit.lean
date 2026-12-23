module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarWeightedApproximateUnit
public import Bost.LocallyCompact.RegularBanachPair
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [NormalSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A]
  [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G) [IsHaarMeasure μ]
  [SFinite μ] (L : ContinuousLength G)

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local notation "B" => WeightedHaarCrossedProduct α μ L

omit [LocallyCompactSpace G] [T2Space G] [NormalSpace G] [IsScalarTower 𝕜 A A]
    [SMulCommClass 𝕜 A A] in
private theorem norm_sub_of_weightedRepresentatives {a b : B} {f g : G → A}
    (ha : a =ᵐ[μ] f) (hb : b =ᵐ[μ] g) : ‖a - b‖ = ∫ x, ‖f x - g x‖ ∂μ := by
  rw [WeightedHaarCrossedProduct.norm_eq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (a : Lp A 1 μ) (b : Lp A 1 μ), ha, hb] with x hs hx hy
  change (a - b : B) x = a x - b x at hs
  rw [hs, hx, hy]

theorem exists_weightedHaar_contractingLeftApproximation {l : Filter A}
    (hl : l.IsApproximateUnit) (hNorm : ∀ᶠ e in l, ‖e‖ ≤ 1)
    (a : B) {ε : ℝ} (hε : 0 < ε) : ∃ b : B, ‖b‖ ≤ 1 ∧ ‖b * a - a‖ < ε := by
  let η := ε / 5
  have hη : 0 < η := by positivity
  obtain ⟨v, hvS, hvclose, hv, hvI⟩ := a.integrable.exists_hasCompactSupport_integral_sub_le hη
  let f := WeightedHaarCrossedProduct.unweight L v
  have hf : Continuous f := ((Real.continuous_exp.comp L.continuous_toFun).inv₀ fun g =>
    (Real.exp_pos (L g)).ne').smul hv
  have hfS : HasCompactSupport f := HasCompactSupport.intro' hvS isClosed_closure (fun g hg => by
    change (L.weight g)⁻¹ • v g = 0
    rw [image_eq_zero_of_notMem_tsupport hg, smul_zero])
  have hfV : weightedRepresentative L f = v := WeightedHaarCrossedProduct.weightedRepresentative_unweight v
  let K := tsupport v
  let δ := η / (μ.real K + 1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hK : IsCompact K := hvS
  letI : NeBot l := hl.neBot
  obtain ⟨e, he, heK⟩ := (hNorm.and (BanachPair.eventually_uniformApproximateUnit_left hl hNorm
    (hK.image hv) hδ)).exists
  obtain ⟨b, hb, hbf⟩ := exists_weightedHaarLeftApproximation α μ L hf hfS e he hη
  let a₀ : B := WeightedHaarCrossedProduct.ofIntegrable f (hfV.symm ▸ hvI)
  have ha₀ : a₀ =ᵐ[μ] v := by
    rw [← hfV]
    exact WeightedHaarCrossedProduct.coe_ofIntegrable _ _
  have hw (g : G) : weightedRepresentative L (fun t => e * f t) g = e * v g := by
    change L.weight g • (e * f g) = e * v g
    rw [← mul_smul_comm, show L.weight g • f g = v g from congrFun hfV g]
  have hcI : Integrable (weightedRepresentative L (fun g => e * f g)) μ :=
    ((ContinuousLinearMap.mul 𝕜 A e).integrable_comp hvI).congr (ae_of_all _ fun g => (hw g).symm)
  let c : B := WeightedHaarCrossedProduct.ofIntegrable (fun g => e * f g) hcI
  have hc : c =ᵐ[μ] fun g => e * v g :=
    (WeightedHaarCrossedProduct.coe_ofIntegrable (α := α) (fun g => e * f g) hcI).trans (ae_of_all _ hw)
  have hc₀ : ‖c - a₀‖ ≤ η := by
    rw [norm_sub_of_weightedRepresentatives α μ L hc ha₀]
    have hI : Integrable (K.indicator fun _ => δ) μ := (integrableOn_const (C := δ)
      (hK.measure_lt_top (μ := μ)).ne).integrable_indicator hK.isClosed.measurableSet
    have hpt (g : G) : ‖e * v g - v g‖ ≤ K.indicator (fun _ => δ) g := by
      by_cases hg : g ∈ K
      · rw [Set.indicator_of_mem hg]
        exact (heK _ ⟨g, hg, rfl⟩).le
      · rw [Set.indicator_of_notMem hg, image_eq_zero_of_notMem_tsupport hg, mul_zero, sub_self, norm_zero]
    have hIe : Integrable (fun g => e * v g) μ := (ContinuousLinearMap.mul 𝕜 A e).integrable_comp hvI
    refine (integral_mono (hIe.sub hvI).norm hI hpt).trans ?_
    rw [integral_indicator hK.isClosed.measurableSet, setIntegral_const]
    change μ.real K * δ ≤ η
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq (by
      dsimp [δ]
      field_simp [ne_of_gt (show 0 < μ.real K + 1 by positivity)])
  have ha : ‖a - a₀‖ ≤ η := (norm_sub_of_weightedRepresentatives α μ L (EventuallyEq.rfl) ha₀).trans_le hvclose
  have hmul : ‖b * a - b * a₀‖ ≤ η := by
    rw [← mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans ha)
  have hsum : ‖b * a - a‖ ≤ η + η + η + η := by
    calc
      _ ≤ ‖b * a - b * a₀‖ + ‖b * a₀ - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η + (‖b * a₀ - c‖ + ‖c - a‖) := add_le_add hmul (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ ≤ η + (η + (‖c - a₀‖ + ‖a₀ - a‖)) := add_le_add le_rfl
        (add_le_add hbf (norm_sub_le_norm_sub_add_norm_sub _ _ _))
      _ ≤ _ := by rw [norm_sub_rev a₀ a]; linarith
  exact ⟨b, hb, hsum.trans_lt (by dsimp [η]; linarith)⟩

end Bost.LocallyCompact
