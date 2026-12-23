module

public import Bost.Connection.Score
public import Bost.LocallyCompact.CosetLayerGain
public import Bost.LocallyCompact.CosetFieldNorms
public import Bost.LocallyCompact.CosetFieldJetControl

@[expose] public section

noncomputable section
open Set Metric MeasureTheory Function
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

def pairingSharpness (C₀ : ℝ) : ℝ := 100*(|C₀|+1)

def pairingRate (C₀ r ε : ℝ) : ℝ := pairingSharpness C₀*r/ε

theorem pairingSharpness_pos (C₀ : ℝ) : 0 < pairingSharpness C₀ := by
  unfold pairingSharpness
  positivity

theorem pairingRate_pos (C₀ : ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) : 0 < pairingRate C₀ r ε :=
  div_pos (mul_pos (pairingSharpness_pos C₀) hr) hε

section Parameters

variable {X : Type*} [PseudoMetricSpace X] {C₀ : ℝ}

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith

private theorem card_finiteScoreBall {R : ℝ} (h : ∀ z : X, (ball z R).Finite) (z : X) :
    (Fintype.card (finiteScoreBall h z) : ℝ) = (ball z R).ncard := by
  rw [Fintype.card_coe]
  change ((h z).toFinset.card : ℝ) = _
  rw [← Set.ncard_eq_toFinset_card _ (h z)]

private theorem log_one_add_le {n A R : ℝ} (hn : 0 ≤ n) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (h : n ≤ Real.exp (A*R)) : Real.log (1+n) ≤ 1+A*R := by
  have h₁ : 1 ≤ Real.exp (A*R) := Real.one_le_exp (mul_nonneg hA hR)
  have hle : 1+n ≤ 2*Real.exp (A*R) := by linarith
  have hlog := Real.log_le_log (by linarith) hle
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hlog
  linarith [log_two_le_one]

theorem pairingRate_entropy (hX : GrowthBound X C₀) {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) (z : X) :
    Real.log (1+(ball z (4*r)).ncard)/pairingRate C₀ r ε ≤ ε := by
  have hΛ := pairingRate_pos C₀ (r := r) (by linarith) hε
  rw [div_le_iff₀ hΛ]
  have hn := hX.ncard_ball_le (R := 4*r) (by linarith) z
  have h := log_one_add_le (Nat.cast_nonneg _) (abs_nonneg C₀) (by linarith) hn
  have he : ε*pairingRate C₀ r ε = pairingSharpness C₀*r := by
    unfold pairingRate
    field_simp
  rw [he]
  unfold pairingSharpness
  nlinarith [abs_nonneg C₀]

theorem pairingRate_fit (hX : GrowthBound X C₀) {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite) (z : X) :
    (Real.log (2*Fintype.card (finiteScoreBall h₄ z)) +
      Real.log (Fintype.card (Option (finiteScoreBall h₆ z))))/pairingRate C₀ r ε ≤ ε := by
  have hΛ := pairingRate_pos C₀ (r := r) (by linarith) hε
  rw [div_le_iff₀ hΛ]
  have he : ε*pairingRate C₀ r ε = pairingSharpness C₀*r := by
    unfold pairingRate
    field_simp
  rw [he]
  have hn₄ := hX.ncard_ball_le (R := 4*r) (by linarith) z
  have hn₆ := hX.ncard_ball_le (R := 6*r) (by linarith) z
  have hpos₄ : (0:ℝ) < Fintype.card (finiteScoreBall h₄ z) := by
    have hz : z ∈ finiteScoreBall h₄ z := (h₄ z).mem_toFinset.mpr (mem_ball_self (by linarith))
    have h0 : 0 < Fintype.card (finiteScoreBall h₄ z) := Fintype.card_pos_iff.mpr ⟨⟨z,hz⟩⟩
    exact_mod_cast h0
  have h₁ : Real.log (2*Fintype.card (finiteScoreBall h₄ z)) ≤ 1+|C₀| *(4*r) := by
    have hle : (2:ℝ)*Fintype.card (finiteScoreBall h₄ z) ≤ 2*Real.exp (|C₀| *(4*r)) := by
      rw [card_finiteScoreBall h₄ z]
      linarith
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hlog
    linarith [log_two_le_one]
  have h₂ : Real.log (Fintype.card (Option (finiteScoreBall h₆ z))) ≤ 1+|C₀| *(6*r) := by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,add_comm,card_finiteScoreBall h₆ z]
    exact log_one_add_le (Nat.cast_nonneg _) (abs_nonneg C₀) (by linarith) hn₆
  unfold pairingSharpness
  nlinarith [abs_nonneg C₀]

theorem pairingRate_tail {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) :
    Real.exp (-(0.05*pairingRate C₀ r ε)) ≤ ε := by
  have hK : 100 ≤ pairingSharpness C₀ := by
    unfold pairingSharpness
    nlinarith [abs_nonneg C₀]
  have hΛ : 1/ε ≤ 0.05*pairingRate C₀ r ε := by
    unfold pairingRate
    rw [div_le_iff₀ hε]
    have : 0.05*(pairingSharpness C₀*r/ε)*ε = 0.05*pairingSharpness C₀*r := by field_simp
    rw [this]
    nlinarith
  have h₁ : Real.exp (-(0.05*pairingRate C₀ r ε)) ≤ Real.exp (-(1/ε)) := Real.exp_le_exp.mpr (by linarith)
  have h₂ : 1/ε ≤ Real.exp (1/ε) := by linarith [Real.add_one_le_exp (1/ε)]
  have h₃ : Real.exp (-(1/ε)) ≤ ε := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) hε]
    simpa only [one_div] using h₂
  exact h₁.trans h₃

theorem pairingRate_count {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (⌊Real.exp (|C₀| *(4*r))⌋₊ : ℝ)*Real.exp (-(0.05*pairingRate C₀ r ε)) ≤ 1 := by
  have hf : (⌊Real.exp (|C₀| *(4*r))⌋₊ : ℝ) ≤ Real.exp (|C₀| *(4*r)) := Nat.floor_le (Real.exp_pos _).le
  have hKr : pairingSharpness C₀*r ≤ pairingRate C₀ r ε := by
    unfold pairingRate
    rw [le_div_iff₀ hε]
    exact mul_le_of_le_one_right (mul_pos (pairingSharpness_pos C₀) (by linarith)).le hε₁
  have h4 : |C₀| *(4*r) ≤ 0.05*pairingRate C₀ r ε := by
    unfold pairingSharpness at hKr
    nlinarith [abs_nonneg C₀]
  calc
    _ ≤ Real.exp (|C₀| *(4*r))*Real.exp (-(|C₀| *(4*r))) :=
      mul_le_mul hf (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; simp

theorem pairingRate_ncard (hX : GrowthBound X C₀) {r : ℝ} (hr : 1 ≤ r) (z : X) :
    (ball z (4*r)).ncard ≤ ⌊Real.exp (|C₀| *(4*r))⌋₊ :=
  Nat.le_floor (hX.ncard_ball_le (by linarith) z)

end Parameters

section Field

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] {C₀ : ℝ}

def pairingField (hX : GrowthBound X C₀) {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) :
    CosetSpatialField G X (X ⊕ (X × Option X)) :=
  CosetSpatialField.intermediateField (Λ := pairingRate C₀ r ε) (by linarith)
    (pairingRate_pos C₀ (r := r) (by linarith) hε) (hX.ball_finite (R := 2*r) (by linarith))
    (hX.ball_finite (R := 4*r) (by linarith)) (hX.ball_finite (R := 6*r) (by linarith))

theorem pairingField_nonneg (hX : GrowthBound X C₀) {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    (P : X →₀ ℝ) (i : X ⊕ (X × Option X)) : 0 ≤ (pairingField (G := G) hX hr hε).field P i := by
  unfold pairingField
  cases i with
  | inl y => exact cosetGibbs_nonneg _ _ 0.70 0.75 0.80 P y
  | inr zx =>
    exact mul_nonneg (cosetGibbs_nonneg _ _ 0.55 0.60 0.65 P zx.1)
      (cosetFitCoordinate_nonneg _ _ _ _ P zx.1 zx.2)

theorem pairingField_abs_le_one (hX : GrowthBound X C₀) {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    (P : X →₀ ℝ) (i : X ⊕ (X × Option X)) : ‖(pairingField (G := G) hX hr hε).field P i‖ ≤ 1 := by
  unfold pairingField
  exact norm_intermediateField_le_one (G := G) _ _ _ _ _ P i

omit [PseudoMetricSpace X] in
private theorem emb_support_eq {S : Finset X} {P : X →₀ ℝ} (hP : P.support ⊆ S) :
    emb S (fun x => P x) = P := by
  rw [emb,Finset.sum_coe_sort (f := fun x => Finsupp.single x (P x)),
    ← Finset.sum_subset hP (fun x _ hx => by rw [Finsupp.notMem_support_iff.mp hx,Finsupp.single_zero])]
  exact P.sum_single

omit [PseudoMetricSpace X] in
theorem measurable_sm_comp {F : (X →₀ ℝ) → ℝ} (hF : Sm F) (S : Finset X)
    {Ω : Type*} [MeasurableSpace Ω] (P : Ω → X →₀ ℝ) (hS : ∀ w, (P w).support ⊆ S)
    (hm : ∀ x, Measurable fun w => P w x) : Measurable fun w => F (P w) := by
  have he : (fun w => F (P w)) = (fun y : S → ℝ => F (emb S y)) ∘ (fun w (x : S) => P w x.1) := by
    funext w
    simp only [Function.comp_apply,emb_support_eq (hS w)]
  rw [he]
  exact (hF S).continuous.measurable.comp (measurable_pi_iff.mpr fun x => hm x.1)

theorem centreScore_eq_sum {r : ℝ} {S : Finset X} {P : X →₀ ℝ} (hP : P.support ⊆ S) (y : X) :
    centreScore r P y = ∑ x ∈ S, P x*centreWindow r x y := by
  unfold centreScore
  exact Finsupp.sum_of_support_subset P hP _ (fun x _ => zero_mul _)

section Average

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (S : Finset X) (P : Ω → X →₀ ℝ)

omit [PseudoMetricSpace X] in
theorem average_apply (hS : ∀ w, (P w).support ⊆ S) (x : X) :
    (∑ z ∈ S, Finsupp.single z (∫ w, P w z ∂ν)) x = ∫ w, P w x ∂ν := by
  rw [Finsupp.finsetSum_apply]
  by_cases hx : x ∈ S
  · rw [Finset.sum_eq_single x (fun z _ hz => Finsupp.single_eq_of_ne hz.symm) (fun h => (h hx).elim),
      Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero (fun z hz => Finsupp.single_eq_of_ne (fun h : x = z => hx (h ▸ hz)))]
    have h0 (w : Ω) : P w x = 0 := Finsupp.notMem_support_iff.mp (fun h => hx (hS w h))
    simp [h0]

omit [PseudoMetricSpace X] in
theorem average_support (hS : ∀ w, (P w).support ⊆ S) :
    (∑ z ∈ S, Finsupp.single z (∫ w, P w z ∂ν)).support ⊆ S := by
  intro x hx
  by_contra h
  apply Finsupp.mem_support_iff.mp hx
  rw [average_apply ν S P hS]
  have h0 (w : Ω) : P w x = 0 := Finsupp.notMem_support_iff.mp (fun h' => h (hS w h'))
  simp [h0]

omit [PseudoMetricSpace X] in
theorem integrable_prob_coord [IsFiniteMeasure ν] (hP : ∀ w, IsProb (P w))
    (hm : ∀ x, Measurable fun w => P w x) (x : X) : Integrable (fun w => P w x) ν := by
  have hPle (w : Ω) : P w x ≤ 1 := by
    rw [← (hP w).2]
    by_cases hx : x ∈ (P w).support
    · exact Finset.single_le_sum (f := fun z => P w z) (fun z _ => (hP w).1 z) hx
    · rw [Finsupp.notMem_support_iff.mp hx]
      exact Finset.sum_nonneg fun z _ => (hP w).1 z
  refine (integrable_const (1:ℝ)).mono' (hm x).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg ((hP w).1 x)]
  exact hPle w

theorem centreScore_average [IsFiniteMeasure ν] (hP : ∀ w, IsProb (P w)) (hS : ∀ w, (P w).support ⊆ S)
    (hm : ∀ x, Measurable fun w => P w x) (r : ℝ) (y : X) :
    centreScore r (∑ z ∈ S, Finsupp.single z (∫ w, P w z ∂ν)) y = ∫ w, centreScore r (P w) y ∂ν := by
  simp_rw [centreScore_eq_sum (hS _) y]
  rw [centreScore_eq_sum (average_support ν S P hS) y,
    integral_finsetSum _ (fun x _ => (integrable_prob_coord ν P hP hm x).mul_const _)]
  simp_rw [integral_mul_const,average_apply ν S P hS]

theorem pairingField_gap (hX : GrowthBound X C₀) {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    [IsProbabilityMeasure ν] (hS : ∀ w, (P w).support ⊆ S) (hm : ∀ x, Measurable fun w => P w x) :
    let Y := (pairingField (G := G) hX hr hε).field
    (∫ v, ∫ u, (pair (cosetSpatialPair r) (Y (P u)) (Y (P u)) -
        pair (cosetSpatialPair r) (Y (P v)) (Y (P u))) ∂ν ∂ν) =
      (∫ w, pair (cosetSpatialPair r) (Y (P w)) (Y (P w)) ∂ν) -
        pair (cosetSpatialPair r) (fun j => ∫ w, Y (P w) j ∂ν) (fun j => ∫ w, Y (P w) j ∂ν) := by
  dsimp only
  let F := pairingField (G := G) hX hr hε
  have hYM (j : X ⊕ (X × Option X)) : Measurable fun w => F.field (P w) j :=
    measurable_sm_comp (F.smooth j) S P hS hm
  have hYint (j : X ⊕ (X × Option X)) : Integrable (fun w => F.field (P w) j) ν :=
    (integrable_const (1:ℝ)).mono' (hYM j).aestronglyMeasurable
      (ae_of_all _ fun w => pairingField_abs_le_one (G := G) hX hr hε (P w) j)
  obtain ⟨K,hK⟩ := F.finite S
  let B : K → K → ℝ := fun i j => cosetSpatialPair r i.1 j.1
  let V : Ω → K → ℝ := fun w i => F.field (P w) i.1
  have hpairK (a b : X ⊕ (X × Option X) → ℝ) (ha : ∀ i ∉ K, a i = 0) (hb : ∀ i ∉ K, b i = 0) :
      pair (cosetSpatialPair r) a b = ∑ i : K, ∑ j : K, B i j*a i.1*b j.1 := by
    rw [pair_fin _ _ _ K ha hb,← Finset.sum_coe_sort K]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_coe_sort K _).symm
  have hYK (w : Ω) (i : X ⊕ (X × Option X)) (hi : i ∉ K) : F.field (P w) i = 0 := hK (P w) (hS w) i hi
  have hbarK (i : X ⊕ (X × Option X)) (hi : i ∉ K) : (∫ w, F.field (P w) i ∂ν) = 0 := by
    simp [hYK _ i hi]
  have hgap := integral_layerPair_gap ν B V (fun i => hYint i.1) (M := 1)
    (fun w i => pairingField_abs_le_one (G := G) hX hr hε (P w) i.1)
  change (∫ v, ∫ u, (pair (cosetSpatialPair r) (F.field (P u)) (F.field (P u)) -
      pair (cosetSpatialPair r) (F.field (P v)) (F.field (P u))) ∂ν ∂ν) =
      (∫ w, pair (cosetSpatialPair r) (F.field (P w)) (F.field (P w)) ∂ν) -
        pair (cosetSpatialPair r) (fun j => ∫ w, F.field (P w) j ∂ν) (fun j => ∫ w, F.field (P w) j ∂ν)
  simp_rw [hpairK _ _ (hYK _) (hYK _)]
  rw [hpairK _ _ hbarK hbarK]
  exact hgap

theorem pairingField_average (hX : GrowthBound X C₀) {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    (hε₁ : ε ≤ 1/1000) [IsProbabilityMeasure ν] (hP : ∀ w, IsProb (P w)) (hS : ∀ w, (P w).support ⊆ S)
    (hm : ∀ x, Measurable fun w => P w x) :
    let Y := (pairingField (G := G) hX hr hε).field
    (∫ w, scoreExcess r (P w) ∂ν)-scoreExcess r (∑ x ∈ S, Finsupp.single x (∫ w, P w x ∂ν))-4*ε ≤
      (∫ w, pair (cosetSpatialPair r) (Y (P w)) (Y (P w)) ∂ν) -
        pair (cosetSpatialPair r) (fun j => ∫ w, Y (P w) j ∂ν) (fun j => ∫ w, Y (P w) j ∂ν) := by
  dsimp only
  have hr₀ : 0 < r := by linarith
  have hΛ := pairingRate_pos C₀ hr₀ hε
  have h₂ : ∀ z : X, (ball z (2*r)).Finite := hX.ball_finite (by linarith)
  have h₄ : ∀ z : X, (ball z (4*r)).Finite := hX.ball_finite (by linarith)
  have h₆ : ∀ z : X, (ball z (6*r)).Finite := hX.ball_finite (by linarith)
  let Λ := pairingRate C₀ r ε
  let F := pairingField (G := G) hX hr hε
  let Pbar := ∑ x ∈ S, Finsupp.single x (∫ w, P w x ∂ν)
  have hPbar (x : X) : Pbar x = ∫ w, P w x ∂ν := average_apply ν S P hS x
  have hPbarS : Pbar.support ⊆ S := average_support ν S P hS
  have hPint := integrable_prob_coord ν P hP hm
  have hPbarProb : IsProb Pbar := by
    refine ⟨fun x => by rw [hPbar]; exact integral_nonneg fun w => (hP w).1 x, ?_⟩
    rw [Finsupp.sum_of_support_subset Pbar hPbarS (fun _ c => c) (fun _ _ => rfl)]
    simp_rw [hPbar]
    rw [← integral_finsetSum _ (fun x _ => hPint x)]
    have h1 (w : Ω) : (∑ x ∈ S, P w x) = 1 := by
      rw [← (hP w).2]
      exact (Finsupp.sum_of_support_subset (P w) (hS w) (fun _ c => c) (fun _ _ => rfl)).symm
    simp_rw [h1]
    simp
  obtain ⟨T₀,hT₀⟩ := centreScore_finite_support hr₀ S h₂
  have hΩ : (univ : Set Ω).Nonempty := nonempty_of_measure_ne_zero (μ := ν) (by simp)
  obtain ⟨w₀,-⟩ := hΩ
  have hne : P w₀ ≠ 0 := by
    intro h
    have h2 := (hP w₀).2
    rw [h] at h2
    simp at h2
  obtain ⟨x₀,-⟩ := Finsupp.support_nonempty_iff.mpr hne
  let T := insert x₀ T₀
  have hn : T.Nonempty := ⟨x₀,Finset.mem_insert_self ..⟩
  have hzero (Q : X →₀ ℝ) (hQ : Q.support ⊆ S) (y : X) (hy : y ∉ T) : centreScore r Q y = 0 :=
    hT₀ Q hQ y (fun h => hy (Finset.mem_insert_of_mem h))
  have hu (w : Ω) : Function.support (cosetGibbs r Λ 0.70 0.75 0.80 (P w)) ⊆ T := by
    intro y hy
    by_contra hh
    have hz := hzero (P w) (hS w) y hh
    exact hy (by simp [cosetGibbs,cosetWeight_zero (by norm_num : (0.70:ℝ)<0.75)
      (show centreScore r (P w) y ≤ 0.70 from hz.trans_le (by norm_num))])
  have hl (w : Ω) : Function.support (cosetGibbs r Λ 0.55 0.60 0.65 (P w)) ⊆ T := by
    intro y hy
    by_contra hh
    have hz := hzero (P w) (hS w) y hh
    exact hy (by simp [cosetGibbs,cosetWeight_zero (by norm_num : (0.55:ℝ)<0.60)
      (show centreScore r (P w) y ≤ 0.55 from hz.trans_le (by norm_num))])
  have hmax (w : Ω) := cosetScoreMaximum_on_chart r (P w) (hP w) T hn (hzero (P w) (hS w))
  have hmaxbar := cosetScoreMaximum_on_chart r Pbar hPbarProb T hn (hzero Pbar hPbarS)
  have hscoreM (y : X) : Measurable fun w => centreScore r (P w) y := by
    simp_rw [centreScore_eq_sum (hS _) y]
    exact Finset.measurable_sum _ fun x _ => (hm x).mul_const _
  have hEint (y : X) : Integrable (fun w => centreScore r (P w) y) ν := by
    refine (integrable_const (1:ℝ)).mono' (hscoreM y).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    have hi := centreScore_mem_Icc r (hP w) y
    rw [Real.norm_of_nonneg hi.1]
    exact hi.2
  have hdom (y : T) : (∫ w, centreScore r (P w) y.1 ∂ν) ≤ cosetScoreMaximum r Pbar := by
    rw [← centreScore_average ν S P hP hS hm r y.1]
    exact hmaxbar.2.choose_spec.2 y.1
  have hqM : Measurable fun w => cosetScoreMaximum r (P w) := by
    have he : (fun w => cosetScoreMaximum r (P w)) = fun w => T.sup' hn (fun y => centreScore r (P w) y) :=
      funext fun w => (hmax w).1
    rw [he]
    have hh := Finset.measurable_sup' hn (f := fun y w => centreScore r (P w) y) (fun y _ => hscoreM y)
    convert hh using 1
    funext w
    rw [Finset.sup'_apply]
  have hφ : Integrable (fun w => max 0 (cosetScoreMaximum r (P w)-0.80)) ν := by
    refine (integrable_const (1:ℝ)).mono' (measurable_const.max (hqM.sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    obtain ⟨y,hy,_⟩ := (hmax w).2
    rw [← hy,Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [(centreScore_mem_Icc r (hP w) y).2])
  have hYM (j : X ⊕ (X × Option X)) : Measurable fun w => F.field (P w) j :=
    measurable_sm_comp (F.smooth j) S P hS hm
  have hYint (j : X ⊕ (X × Option X)) : Integrable (fun w => F.field (P w) j) ν :=
    (integrable_const (1:ℝ)).mono' (hYM j).aestronglyMeasurable
      (ae_of_all _ fun w => pairingField_abs_le_one (G := G) hX hr hε (P w) j)
  have hU (y : T) : Integrable (fun w => cosetGibbs r Λ 0.70 0.75 0.80 (P w) y.1) ν := hYint (.inl y.1)
  have hD (j : FitIndex T h₆) : Integrable (fun w => cosetGibbs r Λ 0.55 0.60 0.65 (P w) j.1.1 *
      cosetLocalFit hr₀ Λ h₄ h₆ (P w) j.1.1 j.2) ν := by
    rcases j with ⟨z,j⟩
    cases j with
    | none => exact hYint (.inr (z.1,none))
    | some x =>
      have hh := hYint (.inr (z.1,some x.1))
      change Integrable (fun w => cosetGibbs r Λ 0.55 0.60 0.65 (P w) z.1 *
        cosetFitCoordinate hr₀ Λ h₄ h₆ (P w) z.1 (some x.1)) ν at hh
      simpa only [cosetFitCoordinate,dite_eq_left x.2] using hh
  have hgain := intermediateField_conditional_gain (G := G) ν hr₀ hΛ hε.le (by linarith)
    (pairingRate_tail hr hε) h₂ h₄ h₆ (pairingRate_entropy hX hr hε) (pairingRate_fit hX hr hε h₄ h₆)
    P hP T hu hl _ (fun w => (hmax w).2) _ hdom hφ (fun y => hEint y.1) hU hD
  have hlhs := pairingField_gap (G := G) ν S P hX hr hε hS hm
  change (∫ w, max 0 (cosetScoreMaximum r (P w)-0.80) ∂ν)-max 0 (cosetScoreMaximum r Pbar-0.80)-4*ε ≤ _
  rw [← hlhs]
  exact hgain

end Average

end Field

section Derivatives

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] {C₀ : ℝ}

theorem pairingField_deriv_zero (hX : GrowthBound X C₀) {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    (P J : X →₀ ℝ) (i : X ⊕ (X × Option X)) (h : (pairingField (G := G) hX hr hε).field P i = 0) :
    Dd J (fun Q => (pairingField (G := G) hX hr hε).field Q i) P = 0 := by
  have hmin : IsMinOn (fun t : ℝ => (pairingField (G := G) hX hr hε).field (P+t • J) i) univ 0 := by
    intro t _
    simp only [zero_smul,add_zero,h,mem_ofPred_eq]
    exact pairingField_nonneg hX hr hε _ i
  exact (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero
    (cosetDirection_hasDerivAt ((pairingField (G := G) hX hr hε).smooth i) P J)

theorem pairingField_fisher (hX : GrowthBound X C₀) {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) {B : ℝ} (hB : 0 ≤ B) (hcutU : ∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B)
    (hcutD : ∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B) (P : X →₀ ℝ) (hP : IsProb P) (ξ ξ' : X) :
    let Y := (pairingField (G := G) hX hr hε).field
    Real.sqrt (∑ᶠ i, (Dd (jump ξ ξ') (fun Q => Y Q i) P)^2/Y P i) ≤
      (4*B+3*pairingSharpness C₀)*dist ξ ξ'/ε := by
  dsimp only
  have hr₀ : 0 < r := by linarith
  have hΛ := pairingRate_pos C₀ hr₀ hε
  let F := pairingField (G := G) hX hr hε
  let f := fun i => (Dd (jump ξ ξ') (fun Q => F.field Q i) P)^2/F.field P i
  obtain ⟨T,hT⟩ := F.finite P.support
  have hf : support f ⊆ T := by
    intro i hi
    by_contra h
    exact hi (by simp only [f,hT P subset_rfl i h,div_zero])
  have hsum : (∑ᶠ i, f i) = ∑ i : T, f i.1 := by
    rw [finsum_eq_sum_of_support_subset _ hf,Finset.sum_coe_sort]
  have hfi := intermediateField_fisher (G := G) hr₀ hΛ (hX.ball_finite (R := 2*r) (by linarith))
    (hX.ball_finite (R := 4*r) (by linarith)) (hX.ball_finite (R := 6*r) (by linarith)) P hP ξ ξ'
    (pairingRate_ncard hX hr) hB hcutU hcutD T
  change (∑ i : T, f i.1) ≤ _ at hfi
  change Real.sqrt (∑ᶠ i, f i) ≤ _
  rw [hsum]
  let K := pairingSharpness C₀
  let d := dist ξ ξ'
  have hK : 0 < K := pairingSharpness_pos C₀
  have hd : 0 ≤ d := dist_nonneg
  have hcount := pairingRate_count (C₀ := C₀) hr hε hε₁
  have hdr : d/r ≤ d/ε := div_le_div_of_nonneg_left hd hε (by linarith)
  have hdr0 : 0 ≤ d/r := div_nonneg hd hr₀.le
  have hsq : (d/r)^2 ≤ (d/ε)^2 := pow_le_pow_left₀ hdr0 hdr 2
  have hΛd : pairingRate C₀ r ε*(d/r) = K*(d/ε) := by
    simp only [K,pairingRate]
    field_simp
  have hbound : (16*(⌊Real.exp (|C₀| * (4*r))⌋₊:ℝ)*B^2*Real.exp (-(0.05*pairingRate C₀ r ε))+
      (17/4)*(pairingRate C₀ r ε)^2)*(d/r)^2 ≤ ((4*B+3*K)*(d/ε))^2 := by
    have h1 : 16*(⌊Real.exp (|C₀| * (4*r))⌋₊:ℝ)*B^2*Real.exp (-(0.05*pairingRate C₀ r ε)) ≤ 16*B^2 := by
      have := mul_le_mul_of_nonneg_left hcount (by positivity : (0:ℝ) ≤ 16*B^2)
      nlinarith
    have h2 : (17/4)*(pairingRate C₀ r ε)^2*(d/r)^2 = (17/4)*(K*(d/ε))^2 := by
      rw [← hΛd]
      ring
    have h3 : 16*(⌊Real.exp (|C₀| * (4*r))⌋₊:ℝ)*B^2*Real.exp (-(0.05*pairingRate C₀ r ε))*(d/r)^2 ≤
        16*B^2*(d/ε)^2 :=
      mul_le_mul h1 hsq (sq_nonneg _) (by positivity)
    have hde : 0 ≤ d/ε := div_nonneg hd hε.le
    nlinarith [mul_nonneg (mul_nonneg hB hK.le) (sq_nonneg (d/ε)), sq_nonneg (K*(d/ε))]
  calc
    _ ≤ Real.sqrt (((4*B+3*K)*(d/ε))^2) := Real.sqrt_le_sqrt (hfi.trans hbound)
    _ = (4*B+3*K)*d/ε := by
      rw [Real.sqrt_sq (mul_nonneg (by positivity) (div_nonneg hd hε.le)),mul_div_assoc]

theorem dirD_comp_linear {A B Λ' : Type*} (π : (A →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (F : (B →₀ ℝ) → Λ' → ℝ) (Js : List (A →₀ ℝ)) (Q : A →₀ ℝ) (j : Λ') :
    dirD (fun Q j => F (π Q) j) Js Q j = dirD F (Js.map π) (π Q) j := by
  induction Js generalizing Q with
  | nil => rfl
  | cons J Js ih =>
    simp only [dirD,List.map_cons]
    congr 1
    funext t
    rw [ih,map_add,map_smul]

theorem pairingField_jets [MulAction.IsPretransitive G X] (hX : GrowthBound X C₀) {r : ℝ}
    (hr : 1 ≤ r) (k : ℕ) :
    ∃ A : ℝ, ∃ d : ℕ, ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 → ∀ P : X →₀ ℝ, IsProb P →
      ∀ js : List (X × X), js.length = k →
        ∑ᶠ i, |dirD (pairingField (G := G) hX hr hε).field (js.map fun j => jump j.1 j.2) P i| ≤
          A*ε⁻¹^d := by
  obtain ⟨C,d,hC,hctl⟩ := exists_intermediateField_control k
  let N := ⌊Real.exp (|C₀| * (4*r))⌋₊
  let K := pairingSharpness C₀
  have hr₀ : 0 < r := by linarith
  refine ⟨C*(1+(N:ℝ))^k*(1+K*r)^(k+d),k+d,fun {ε} hε hε₁ P hP js hjs => ?_⟩
  have hne : P ≠ 0 := by
    intro h
    have h2 := hP.2
    rw [h] at h2
    simp at h2
  obtain ⟨x₀,-⟩ := Finsupp.support_nonempty_iff.mpr hne
  choose s hs using fun x : X => MulAction.exists_smul_eq G x₀ x
  let π : (G →₀ ℝ) →ₗ[ℝ] (X →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ (fun g : G => g • x₀)
  let P' := P.mapDomain s
  let js' := js.map fun j => (s j.1,s j.2)
  have hπP : π P' = P := by
    change (P.mapDomain s).mapDomain (fun g : G => g • x₀) = P
    rw [← Finsupp.mapDomain_comp]
    have he : ((fun g : G => g • x₀) ∘ s) = id := funext fun x => hs x
    rw [he,Finsupp.mapDomain_id]
  have hπJ (a b : X) : π (jump (s a) (s b)) = jump a b := by
    change (Finsupp.lmapDomain ℝ ℝ (fun g : G => g • x₀)) (Finsupp.single (s a) 1 - Finsupp.single (s b) 1) = _
    rw [map_sub]
    simp [Finsupp.mapDomain_single,hs,jump]
  have hP' : IsProb P' := isProb_mapDomain s hP
  have hΛ1 : 1 ≤ pairingRate C₀ r ε := by
    unfold pairingRate
    rw [le_div_iff₀ hε]
    have : 100 ≤ K := by
      change 100 ≤ 100*(|C₀|+1)
      nlinarith [abs_nonneg C₀]
    nlinarith
  have key := hctl (G := G) (X := X) hr₀ hΛ1 (hX.ball_finite (R := 2*r) (by linarith))
    (hX.ball_finite (R := 4*r) (by linarith)) (hX.ball_finite (R := 6*r) (by linarith)) x₀
    (N := N) (pairingRate_ncard hX hr) P' hP' js' (by simp [js',hjs])
  have hmap : ((js'.map fun j => jump j.1 j.2).map π) = js.map fun j => jump j.1 j.2 := by
    simp only [js',List.map_map]
    exact List.map_congr_left fun j _ => hπJ j.1 j.2
  have hdir (i : X ⊕ (X × Option X)) :
      dirD ((CosetSpatialField.intermediateField hr₀ (zero_lt_one.trans_le hΛ1)
        (hX.ball_finite (R := 2*r) (by linarith)) (hX.ball_finite (R := 4*r) (by linarith))
        (hX.ball_finite (R := 6*r) (by linarith))).pullback (G := G) x₀).Y
        (js'.map fun j => jump j.1 j.2) P' i =
      dirD (pairingField (G := G) hX hr hε).field (js.map fun j => jump j.1 j.2) P i := by
    have h := dirD_comp_linear π (pairingField (G := G) hX hr hε).field (js'.map fun j => jump j.1 j.2) P' i
    rw [hmap,hπP] at h
    exact h
  refine ((finsum_congr fun i => by rw [← hdir i]).trans_le key).trans ?_
  have hΛle : 1+pairingRate C₀ r ε ≤ (1+K*r)*ε⁻¹ := by
    have h1 : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr hε₁
    have he : pairingRate C₀ r ε = K*r*ε⁻¹ := by unfold pairingRate; rw [div_eq_mul_inv]
    rw [he,add_mul,one_mul]
    linarith
  have hN0 : (0:ℝ) ≤ 1+N := by positivity
  have hΛ0 : (0:ℝ) ≤ 1+pairingRate C₀ r ε := by linarith
  calc
    C*((1+pairingRate C₀ r ε)*(1+N))^k*(1+pairingRate C₀ r ε)^d =
        C*(1+(N:ℝ))^k*(1+pairingRate C₀ r ε)^(k+d) := by rw [mul_pow,pow_add]; ring
    _ ≤ C*(1+(N:ℝ))^k*((1+K*r)*ε⁻¹)^(k+d) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ0 hΛle _) (by positivity)
    _ = C*(1+(N:ℝ))^k*(1+K*r)^(k+d)*ε⁻¹^(k+d) := by rw [mul_pow]; ring

end Derivatives

section Statement

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] {C₀ : ℝ}

theorem pairingField_mass (hX : GrowthBound X C₀) {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) (P : X →₀ ℝ) :
    (support ((pairingField (G := G) hX hr hε).field P)).Finite ∧
      ∑ᶠ i, (pairingField (G := G) hX hr hε).field P i ≤ 2 := by
  obtain ⟨T,hT⟩ := (pairingField (G := G) hX hr hε).finite P.support
  have hs : support ((pairingField (G := G) hX hr hε).field P) ⊆ T := fun i hi => by
    by_contra h
    exact hi (hT P subset_rfl i h)
  refine ⟨T.finite_toSet.subset hs,?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs,← Finset.sum_coe_sort]
  exact intermediateField_mass (G := G) (by linarith) (pairingRate_pos C₀ (r := r) (by linarith) hε)
    (hX.ball_finite (R := 2*r) (by linarith)) (hX.ball_finite (R := 4*r) (by linarith))
    (hX.ball_finite (R := 6*r) (by linarith)) P T

theorem pairing [MulAction.IsPretransitive G X] (hX : GrowthBound X C₀) :
    Countable (X ⊕ (X × Option X)) ∧
    ∃ C : ℝ, ∀ {r : ℝ} (hr : 1 ≤ r),
      (∀ i j : X ⊕ (X × Option X), cosetSpatialPair r i j = cosetSpatialPair r j i) ∧
      (∀ i j : X ⊕ (X × Option X), |cosetSpatialPair r i j| ≤ 1) ∧
      (∀ (g : G) (i j : X ⊕ (X × Option X)), cosetSpatialPair r (g • i) (g • j) = cosetSpatialPair r i j) ∧
      (∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1/1000 →
        let Y := (pairingField (G := G) hX hr hε).field
        (∀ (g : G) P i, Y (P.mapDomain (g • ·)) (g • i) = Y P i) ∧
        (∀ P, IsProb P → (∀ i, 0 ≤ Y P i) ∧ (support (Y P)).Finite ∧ ∑ᶠ i, Y P i ≤ 2) ∧
        (∀ i, Sm fun P => Y P i) ∧
        (∀ S : Finset X, ∃ T : Finset (X ⊕ (X × Option X)),
          ∀ P : X →₀ ℝ, P.support ⊆ S → ∀ i ∉ T, Y P i = 0) ∧
        (∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (S : Finset X)
          (P : Ω → X →₀ ℝ), (∀ w, IsProb (P w)) → (∀ w, (P w).support ⊆ S) →
          (∀ x, Measurable fun w => P w x) →
          (∫ w, scoreExcess r (P w) ∂ν)-scoreExcess r (∑ x ∈ S, Finsupp.single x (∫ w, P w x ∂ν))-4*ε ≤
            (∫ w, pair (cosetSpatialPair r) (Y (P w)) (Y (P w)) ∂ν) -
              pair (cosetSpatialPair r) (fun i => ∫ w, Y (P w) i ∂ν) (fun i => ∫ w, Y (P w) i ∂ν)) ∧
        (∀ P, IsProb P → ∀ ξ ξ' : X,
          (∀ i, Y P i = 0 → Dd (jump ξ ξ') (fun Q => Y Q i) P = 0) ∧
          Real.sqrt (∑ᶠ i, (Dd (jump ξ ξ') (fun Q => Y Q i) P)^2/Y P i) ≤ C*dist ξ ξ'/ε)) ∧
      ∀ k : ℕ, ∃ A : ℝ, ∃ d : ℕ, ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1/1000 → ∀ P : X →₀ ℝ, IsProb P →
        ∀ js : List (X × X), js.length = k →
          ∑ᶠ i, |dirD (pairingField (G := G) hX hr hε).field (js.map fun j => jump j.1 j.2) P i| ≤
            A*ε⁻¹^d := by
  have := hX.countable
  obtain ⟨B₁,hB₁,hc₁⟩ := exists_scoreCutoff_deriv_bound (by norm_num : (0.70:ℝ) < 0.75)
  obtain ⟨B₂,hB₂,hc₂⟩ := exists_scoreCutoff_deriv_bound (by norm_num : (0.55:ℝ) < 0.60)
  refine ⟨inferInstance,4*max B₁ B₂+3*pairingSharpness C₀,fun {r} hr => ⟨cosetSpatialPair_symm r,
    cosetSpatialPair_abs_le r,fun g i j => cosetSpatialPair_smul r g i j,fun {ε} hε hε₁ => ?_,fun k => ?_⟩⟩
  · dsimp only
    refine ⟨(pairingField (G := G) hX hr hε).equivariant,fun P _ =>
      ⟨fun i => pairingField_nonneg hX hr hε P i,pairingField_mass hX hr hε P⟩,
      (pairingField (G := G) hX hr hε).smooth,(pairingField (G := G) hX hr hε).finite,?_,
      fun P hP ξ ξ' => ⟨fun i h => pairingField_deriv_zero hX hr hε P _ i h,
        pairingField_fisher hX hr hε (by linarith) (le_max_of_le_left hB₁)
          (fun t => (hc₁ t).trans (le_max_left _ _)) (fun t => (hc₂ t).trans (le_max_right _ _)) P hP ξ ξ'⟩⟩
    intro Ω _ ν _ S P hP hS hm
    exact pairingField_average ν S P hX hr hε hε₁ hP hS hm
  · obtain ⟨A,d,h⟩ := pairingField_jets (G := G) hX hr k
    exact ⟨A,d,fun {ε} hε hε₁ => h hε (by linarith)⟩

end Statement

end Bost.LocallyCompact
