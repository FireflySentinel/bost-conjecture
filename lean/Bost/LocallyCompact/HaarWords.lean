module

public import Bost.LocallyCompact.HaarLabels
public import Bost.LocallyCompact.HaarConvolution
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Finset

namespace Bost.LocallyCompact

namespace HaarWords

variable {𝕜 G R : Type*} [NormedField 𝕜] [Group G] [NormedRing R] [NormedSpace 𝕜 R]

def endpoint : List (HaarLabel G) → HaarLabel G
  | [] => HaarLabel.star
  | g :: gs => HaarLabel.mul g (endpoint gs)

theorem endpoint_append (g h : List (HaarLabel G)) :
    endpoint (g ++ h) = HaarLabel.mul (endpoint g) (endpoint h) := by
  induction g with
  | nil => rfl
  | cons g gs ih =>
    change HaarLabel.mul g (endpoint (gs ++ h)) =
      HaarLabel.mul (HaarLabel.mul g (endpoint gs)) (endpoint h)
    rw [ih, HaarLabel.mul_assoc]

def coefficient (α : IsometricAction 𝕜 G R) (p : HaarLabel G → R) : List (HaarLabel G) → R
  | [] => 1
  | g :: gs => p g * α (HaarLabel.groupValue g) (coefficient α p gs)

theorem coefficient_append (α : IsometricAction 𝕜 G R) (p : HaarLabel G → R)
    (g h : List (HaarLabel G)) :
    coefficient α p (g ++ h) = coefficient α p g * α (HaarLabel.groupValue (endpoint g)) (coefficient α p h) := by
  induction g with
  | nil => simp [coefficient, endpoint]
  | cons x xs ih =>
    simp only [List.cons_append, coefficient, ih, endpoint, HaarLabel.groupValue_mul,
      map_mul, mul_assoc]
    rfl

theorem coefficient_adjacent (α : IsometricAction 𝕜 G R) (p : HaarLabel G → R)
    (before after : List (HaarLabel G)) (g h : HaarLabel G) :
    coefficient α p (before ++ g :: h :: after) =
      coefficient α p before * α (HaarLabel.groupValue (endpoint before))
        ((p g * α (HaarLabel.groupValue g) (p h)) *
          α (HaarLabel.groupValue (HaarLabel.mul g h)) (coefficient α p after)) := by
  rw [coefficient_append]
  simp only [coefficient, HaarLabel.groupValue_mul, map_mul, mul_assoc]
  rfl

theorem norm_coefficient_le [NormOneClass R] (α : IsometricAction 𝕜 G R) (p : HaarLabel G → R)
    (g : List (HaarLabel G)) :
    ‖coefficient α p g‖ ≤ (g.map (fun x => ‖p x‖)).prod := by
  induction g with
  | nil => simp [coefficient]
  | cons x xs ih =>
    calc
      ‖coefficient α p (x :: xs)‖ ≤ ‖p x‖ * ‖coefficient α p xs‖ := by
        simpa only [coefficient, IsometricAction.norm_apply] using
          norm_mul_le (p x) (α (HaarLabel.groupValue x) (coefficient α p xs))
      _ ≤ _ := by
        rw [List.map_cons, List.prod_cons]
        exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

def groupEndpoint (n : ℕ) (g : Fin n → HaarLabel G) : G :=
  HaarLabel.groupValue (endpoint (List.ofFn g))

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_groupEndpoint (n : ℕ) : Continuous (groupEndpoint (G := G) n) := by
  induction n with
  | zero =>
    have he : groupEndpoint (G := G) 0 = fun _ => 1 := by funext g; simp [groupEndpoint, endpoint]
    rw [he]
    exact continuous_const
  | succ n ih =>
    have hhead : Continuous fun g : Fin (n+1) → HaarLabel G => HaarLabel.groupValue (g 0) :=
      HaarLabel.continuous_groupValue.comp (continuous_apply 0)
    have htail : Continuous (Fin.tail : (Fin (n+1) → HaarLabel G) → Fin n → HaarLabel G) :=
      continuous_pi fun i => continuous_apply i.succ
    have he : groupEndpoint (G := G) (n+1) = fun g => HaarLabel.groupValue (g 0) * groupEndpoint n (Fin.tail g) := by
      funext g
      rw [show Fin.tail g = (fun i => g i.succ) from rfl]
      simp [groupEndpoint, List.ofFn_succ, endpoint]
    rw [he]
    exact hhead.mul (ih.comp htail)

variable (α : IsometricAction 𝕜 G R) [α.StronglyContinuous] (p : HaarLabel G → R)

def wordCoeff (n : ℕ) (g : Fin n → HaarLabel G) : R := coefficient α p (List.ofFn g)

theorem stronglyMeasurable_wordCoeff (hp : StronglyMeasurable p) (n : ℕ) :
    StronglyMeasurable (wordCoeff α p n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : Measurable (Fin.tail : (Fin (n+1) → HaarLabel G) → Fin n → HaarLabel G) :=
      Measurable.of_eval fun i => measurable_pi_apply i.succ
    have hp' : StronglyMeasurable fun g : Fin (n+1) → HaarLabel G => p (g 0) :=
      hp.comp_measurable (measurable_pi_apply 0)
    have hg : StronglyMeasurable fun g : Fin (n+1) → HaarLabel G => HaarLabel.groupValue (g 0) :=
      (HaarLabel.measurable_groupValue (G := G).comp (measurable_pi_apply (0 : Fin (n+1)))).stronglyMeasurable
    have ht := α.continuous_uncurry.comp_stronglyMeasurable (hg.prodMk (ih.comp_measurable hm))
    have he : wordCoeff α p (n+1) = fun g => p (g 0) * α (HaarLabel.groupValue (g 0)) (wordCoeff α p n (Fin.tail g)) := by
      funext g
      rw [show Fin.tail g = (fun i => g i.succ) from rfl]
      simp [wordCoeff, List.ofFn_succ, coefficient]
    rw [he]
    exact hp'.mul ht

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [α.StronglyContinuous] in
theorem norm_wordCoeff_le [NormOneClass R] (n : ℕ) (g : Fin n → HaarLabel G) :
    ‖wordCoeff α p n g‖ ≤ ∏ i, ‖p (g i)‖ := by
  simpa [wordCoeff, List.map_ofFn, List.prod_ofFn] using norm_coefficient_le α p (List.ofFn g)

section Integral

variable (ν : Measure (HaarLabel G)) [SigmaFinite ν]

abbrev wordMeasure (n : ℕ) : Measure (Fin n → HaarLabel G) :=
  Measure.pi (fun _ => ν)

private def headTail (n : ℕ) : (Fin (n+1) → HaarLabel G) ≃ᵐ
    HaarLabel G × (Fin n → HaarLabel G) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => HaarLabel G) 0

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
private theorem measurePreserving_headTail (n : ℕ) :
    MeasurePreserving (headTail (G := G) n) (wordMeasure ν (n+1)) (ν.prod (wordMeasure ν n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
private theorem headTail_symm (n : ℕ) (z : HaarLabel G × (Fin n → HaarLabel G)) :
    (headTail n).symm z = Fin.cons z.1 z.2 := by
  simp [headTail, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [BorelSpace G] in
theorem lintegral_word_product {F : HaarLabel G → ℝ≥0∞} (hF : Measurable F) (n : ℕ) :
    (∫⁻ g, ∏ i, F (g i) ∂wordMeasure ν n) = (∫⁻ x, F x ∂ν) ^ n := by
  induction n with
  | zero => simp [wordMeasure, Measure.pi_empty_univ]
  | succ n ih =>
    have he := (measurePreserving_headTail ν n).symm (headTail n)
    have hm : Measurable fun g : Fin (n+1) → HaarLabel G => ∏ i, F (g i) :=
      Finset.measurable_prod _ fun i _ => hF.comp (measurable_pi_apply i)
    rw [← he.lintegral_comp hm]
    have hf (z : HaarLabel G × (Fin n → HaarLabel G)) :
        (∏ i, F ((headTail n).symm z i)) = F z.1 * ∏ i, F (z.2 i) := by
      rw [headTail_symm, Fin.prod_univ_succ]
      rfl
    simp only [hf]
    have hg : Measurable fun g : Fin n → HaarLabel G => ∏ i, F (g i) :=
      Finset.measurable_prod _ fun i _ => hF.comp (measurable_pi_apply i)
    calc
      (∫⁻ z : HaarLabel G × (Fin n → HaarLabel G), F z.1 * ∏ i, F (z.2 i) ∂ν.prod (wordMeasure ν n)) =
          (∫⁻ x, F x ∂ν) * ∫⁻ g, ∏ i, F (g i) ∂wordMeasure ν n := lintegral_prod_mul hF.aemeasurable hg.aemeasurable
      _ = _ := by rw [ih, pow_succ']

variable [NormOneClass R] [NormedSpace ℝ R]

def totalLength (ell : G → ℝ) (n : ℕ) (g : Fin n → HaarLabel G) : ℝ :=
  ∑ i, ell (HaarLabel.groupValue (g i))

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem totalLength_snoc (ell : G → ℝ) (n : ℕ) (g : Fin n → HaarLabel G) (a : HaarLabel G) :
    totalLength ell (n+1) (Fin.snoc g a) = totalLength ell n g + ell (HaarLabel.groupValue a) := by
  rw [totalLength,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,totalLength]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
omit [α.StronglyContinuous] in
theorem lintegral_weighted_word_le (hp : StronglyMeasurable p) (ell : G → ℝ) (hell : Measurable ell)
    (a : ℝ) (n : ℕ) :
    (∫⁻ g, ‖Real.exp (a * totalLength ell n g) • wordCoeff α p n g‖ₑ ∂wordMeasure ν n) ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (a * ell (HaarLabel.groupValue x)) * ‖p x‖) ∂ν) ^ n := by
  let w : HaarLabel G → ℝ := fun x => Real.exp (a * ell (HaarLabel.groupValue x)) * ‖p x‖
  have hw : Measurable w := (Real.continuous_exp.measurable.comp
    (measurable_const.mul (hell.comp HaarLabel.measurable_groupValue))).mul hp.norm.measurable
  have hb (g : Fin n → HaarLabel G) :
      ‖Real.exp (a * totalLength ell n g) • wordCoeff α p n g‖ₑ ≤ ∏ i, ENNReal.ofReal (w (g i)) := by
    rw [enorm_smul, Real.enorm_eq_ofReal (Real.exp_nonneg _), ← ofReal_norm,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have hm : Real.exp (a * totalLength ell n g) * ‖wordCoeff α p n g‖ ≤ ∏ i, w (g i) := by
      dsimp only [w, totalLength]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_wordCoeff_le α p n g) (Real.exp_nonneg _)
    exact (ENNReal.ofReal_le_ofReal hm).trans_eq
      (ENNReal.ofReal_prod_of_nonneg (fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)))
  calc
    (∫⁻ g, ‖Real.exp (a * totalLength ell n g) • wordCoeff α p n g‖ₑ ∂wordMeasure ν n) ≤
        ∫⁻ g, ∏ i, ENNReal.ofReal (w (g i)) ∂wordMeasure ν n := lintegral_mono hb
    _ = _ := lintegral_word_product ν hw.ennreal_ofReal n

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
omit [α.StronglyContinuous] in
theorem lintegral_word_tail_le (hp : StronglyMeasurable p) (ell : G → ℝ) (hell : Measurable ell)
    (a L : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (∫⁻ g in {g | L ≤ totalLength ell n g}, ‖wordCoeff α p n g‖ₑ ∂wordMeasure ν n) ≤
      ENNReal.ofReal (Real.exp (-a * L)) *
        (∫⁻ x, ENNReal.ofReal (Real.exp (a * ell (HaarLabel.groupValue x)) * ‖p x‖) ∂ν) ^ n := by
  have hlen : Measurable (totalLength (G := G) ell n) := Finset.measurable_sum _
    fun i _ => (hell.comp HaarLabel.measurable_groupValue).comp (measurable_pi_apply i)
  have hs : MeasurableSet {g : Fin n → HaarLabel G | L ≤ totalLength ell n g} :=
    hlen (measurableSet_Ici (a := L))
  rw [← lintegral_indicator hs]
  calc
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (-a * L)) *
        ‖Real.exp (a * totalLength ell n g) • wordCoeff α p n g‖ₑ ∂wordMeasure ν n := by
      apply lintegral_mono
      intro g
      dsimp only
      by_cases h : L ≤ totalLength ell n g
      · rw [Set.indicator_of_mem (show g ∈ {g | L ≤ totalLength ell n g} from h), enorm_smul,
          Real.enorm_eq_ofReal (Real.exp_nonneg _), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← Real.exp_add]
        refine le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp ?_))
        rw [neg_mul, ← sub_eq_neg_add, ← mul_sub]
        exact mul_nonneg ha (sub_nonneg.mpr h)
      · rw [Set.indicator_of_notMem (show g ∉ {g | L ≤ totalLength ell n g} from h)]
        exact bot_le
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact lintegral_weighted_word_le α p ν hp ell hell a n

theorem integrable_weighted_word (hp : StronglyMeasurable p) (ell : G → ℝ) (hell : Measurable ell) (a : ℝ)
    (h : Integrable (fun x => Real.exp (a * ell (HaarLabel.groupValue x)) * ‖p x‖) ν) (n : ℕ) :
    Integrable (fun g => Real.exp (a * totalLength ell n g) • wordCoeff α p n g) (wordMeasure ν n) := by
  have hlen : Measurable (totalLength (G := G) ell n) :=
    Finset.measurable_sum _ fun i _ => (hell.comp HaarLabel.measurable_groupValue).comp (measurable_pi_apply i)
  have ha : Measurable (fun _ : Fin n → HaarLabel G => a) := measurable_const
  have hsm := (Real.continuous_exp.measurable.comp (ha.mul hlen)).stronglyMeasurable.smul
    (stronglyMeasurable_wordCoeff α p hp n)
  refine ⟨hsm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  exact (lintegral_weighted_word_le α p ν hp ell hell a n).trans_lt <|
    ENNReal.pow_lt_top (lt_of_le_of_lt (lintegral_mono fun x => by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)) h.hasFiniteIntegral)

end Integral

end HaarWords
end Bost.LocallyCompact
