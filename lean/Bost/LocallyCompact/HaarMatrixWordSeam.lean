module

public import Bost.LocallyCompact.HaarTaggedMerge
public import Mathlib.Data.Matrix.Mul

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Bost.Analytic WithLp

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

theorem taggedCoefficient_add_ae (a b : B) :
    taggedCoefficient α (a+b) =ᵐ[HaarLabel.measure μ] fun g => taggedCoefficient α a g+taggedCoefficient α b g := by
  have he : MeasurableSet {g | taggedCoefficient α (a+b) g = taggedCoefficient α a g+taggedCoefficient α b g} :=
    (stronglyMeasurable_taggedCoefficient α (a+b)).measurableSet_eq_fun
      ((stronglyMeasurable_taggedCoefficient α a).add (stronglyMeasurable_taggedCoefficient α b))
  change ∀ᵐ g ∂(Measure.dirac HaarLabel.star + μ.map HaarLabel.ofGroup),
    taggedCoefficient α (a+b) g = taggedCoefficient α a g+taggedCoefficient α b g
  rw [ae_add_measure_iff,ae_dirac_iff he,ae_map_iff HaarLabel.measurableEmbedding_ofGroup.measurable.aemeasurable he]
  constructor
  · simp only [taggedCoefficient_star,map_add]
  · have h := HaarCrossedProduct.coe_add (ofLp a).snd (ofLp b).snd
    filter_upwards [h] with g hg
    simp only [taggedCoefficient_ofGroup]
    change includeIdeal 𝕜 (((ofLp a).snd+(ofLp b).snd : HaarCrossedProduct α μ) g) = _
    rw [hg,Pi.add_apply,map_add]

theorem taggedCoefficient_zero_ae :
    taggedCoefficient α (0 : B) =ᵐ[HaarLabel.measure μ] 0 := by
  have h := taggedCoefficient_add_ae α (0:B) 0
  filter_upwards [h] with g hg
  rw [zero_add] at hg
  have he : taggedCoefficient α (0:B) g + (0:A₁) = taggedCoefficient α (0:B) g + taggedCoefficient α (0:B) g :=
    (add_zero _).trans hg
  exact (add_left_cancel he).symm

omit [CompleteSpace V] in
theorem integral_apply_taggedCoefficient_additive (L : HaarLabel G → A₁ →L[ℝ] V)
    (hL : StronglyMeasurable L) {M : ℝ} (hM : ∀ g, ‖L g‖ ≤ M) :
    ∀ a : B, Integrable (fun g => L g (taggedCoefficient α a g)) (HaarLabel.measure μ) := by
  intro a
  have hc : Continuous (fun v : (A₁ →L[ℝ] V) × A₁ => v.1 v.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ((integrable_taggedCoefficient α a).norm.const_mul M).mono'
    (hc.comp_stronglyMeasurable (hL.prodMk (stronglyMeasurable_taggedCoefficient α a))).aestronglyMeasurable ?_
  exact ae_of_all _ (fun g => ((L g).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hM g) (norm_nonneg _)))

def taggedCoefficientIntegral (L : HaarLabel G → A₁ →L[ℝ] V)
    (hL : StronglyMeasurable L) {M : ℝ} (hM : ∀ g, ‖L g‖ ≤ M) : B →+ V where
  toFun a := ∫ g, L g (taggedCoefficient α a g) ∂HaarLabel.measure μ
  map_zero' := integral_eq_zero_of_ae (by
    filter_upwards [taggedCoefficient_zero_ae (μ := μ) α] with g hg
    change L g (taggedCoefficient α (0:B) g) = 0
    rw [hg,Pi.zero_apply,map_zero])
  map_add' a b := by
    rw [← integral_add (integral_apply_taggedCoefficient_additive α L hL hM a)
      (integral_apply_taggedCoefficient_additive α L hL hM b)]
    apply integral_congr_ae
    filter_upwards [taggedCoefficient_add_ae α a b] with g hg
    simp only [hg,map_add]

theorem integral_taggedMatrixPair_merge {ι : Type*} [Fintype ι] (a b : Matrix ι ι B) (i j : ι)
    (L : HaarLabel G → A₁ →L[ℝ] V) (hL : StronglyMeasurable L) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ g, ‖L g‖ ≤ M) :
    (∫ g, L g (taggedCoefficient α ((a*b) i j) g) ∂HaarLabel.measure μ) =
      ∑ k, ∫ z : HaarLabel G × HaarLabel G,
        L (HaarLabel.mul z.1 z.2) (taggedPairCoefficient α (a i k) (b k j) z) ∂(HaarLabel.measure μ).prod (HaarLabel.measure μ) := by
  let T := taggedCoefficientIntegral (μ := μ) α L hL hb
  change T ((a*b) i j) = _
  rw [Matrix.mul_apply,_root_.map_sum]
  exact Finset.sum_congr rfl (fun k _ => integral_taggedPair_merge α _ _ L hL hM hb)

end Bost.LocallyCompact.HaarWords
