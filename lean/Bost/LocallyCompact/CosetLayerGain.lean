module

public import Bost.LocallyCompact.CosetLayerFubini
public import Bost.LocallyCompact.CosetPairingGain
public import Bost.LocallyCompact.CosetDyadicScales
public import Bost.An.Conn.Gain

@[expose] public section

noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {I S : Type*} [Fintype I] [MeasurableSpace S]

theorem integral_layerPair_gap (ν : Measure S) [IsProbabilityMeasure ν]
    (B : I → I → ℝ) (Y : S → I → ℝ) (hY : ∀ i, Integrable (fun s => Y s i) ν)
    {M : ℝ} (hM : ∀ s i, ‖Y s i‖ ≤ M) :
    (∫ v, ∫ u, ((∑ i, ∑ j, B i j*Y u i*Y u j)-(∑ i, ∑ j, B i j*Y v i*Y u j)) ∂ν ∂ν) =
      (∫ u, ∑ i, ∑ j, B i j*Y u i*Y u j ∂ν) -
        ∑ i, ∑ j, B i j*(∫ v, Y v i ∂ν)*(∫ u, Y u j ∂ν) := by
  let W := fun s => ∑ i, ∑ j, B i j*Y s i*Y s j
  let F := fun v u => ∑ i, ∑ j, B i j*Y v i*Y u j
  let J := fun i => ∫ t, Y t i ∂ν
  let V := fun v => ∑ i, ∑ j, B i j*Y v i*J j
  have hW : Integrable W ν := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have h := (hY j).bdd_mul (c := M) (hY i).aestronglyMeasurable (ae_of_all _ fun s => hM s i)
    simpa only [mul_assoc] using h.const_mul (B i j)
  have hF (v : S) : Integrable (F v) ν :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hY j).const_mul _
  have hV : Integrable V ν :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((hY i).const_mul _).mul_const _
  have hterm (v : S) : (∫ u, W u-F v u ∂ν) = (∫ u, W u ∂ν)-V v := by
    rw [integral_sub hW (hF v)]
    congr 1
    change (∫ u, ∑ i, ∑ j, B i j*Y v i*Y u j ∂ν) = _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hY j).const_mul _)]
    simp_rw [integral_finsetSum _ (fun j _ => (hY j).const_mul _),integral_const_mul]
    rfl
  change (∫ v, ∫ u, W u-F v u ∂ν ∂ν) = _
  simp_rw [hterm]
  rw [integral_sub (integrable_const _) hV,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  congr 1
  change (∫ v, ∑ i, ∑ j, B i j*Y v i*J j ∂ν) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ((hY i).const_mul _).mul_const _)]
  simp_rw [integral_finsetSum _ (fun j _ => ((hY _).const_mul _).mul_const _),integral_mul_const,integral_const_mul]
  rfl

theorem stronglyMeasurable_timeSample_integral {d : ℝ} (hd : 0 < d)
    (c : S → ℝ) (hc : Measurable c) (F : S × ℝ → ℝ) (hF : Measurable F) :
    StronglyMeasurable fun x => ∫ u, F (x,u) ∂timeSample d (c x) := by
  simp_rw [integral_timeSample hd]
  have h : Measurable fun p : S × ℝ => mo d (c p.1-p.2)*F p :=
    ((mo_cont d).measurable.comp ((hc.comp measurable_fst).sub measurable_snd)).mul hF
  exact h.stronglyMeasurable.integral_prod_right'

theorem stronglyMeasurable_timeSample_pair {d : ℝ} (hd : 0 < d)
    (F : ℝ × ℝ → ℝ) (hF : Measurable F) :
    StronglyMeasurable fun w => ∫ v, ∫ u, F (v,u) ∂timeSample d w ∂timeSample d w := by
  refine stronglyMeasurable_timeSample_integral hd id measurable_id
    (fun p : ℝ × ℝ => ∫ u, F (p.2,u) ∂timeSample d p.1) ?_
  refine (stronglyMeasurable_timeSample_integral hd Prod.fst measurable_fst
    (fun p : (ℝ × ℝ) × ℝ => F (p.1.2,p.2)) ?_).measurable
  exact hF.comp (measurable_fst.snd.prodMk measurable_snd)

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

omit [IsIsometricSMul G X] in
theorem centreScore_timeSample (o : X) (r : ℝ) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ)
    {E : ℝ → ℝ} {d a : ℝ} (hd : 0 < d) (hE : Dist E a) (s w : ℝ) (y : X) :
    (∫ u, centreScore r ((avg E v b (s+u)).mapDomain (· • o)) y ∂timeSample d w) =
      centreScore r ((avg (cv d E) v b (s+w)).mapDomain (· • o)) y := by
  simp_rw [centreScore_mapDomain o r _ y]
  rw [moll_integral hd,ev_avg_cv hb hE hd]
  unfold cv
  simp_rw [add_sub_assoc]

theorem cosetScoreMaximum_on_chart (r : ℝ) (P : X →₀ ℝ) (hP : IsProb P)
    (T : Finset X) (hT : T.Nonempty) (hf : ∀ y ∉ T, centreScore r P y = 0) :
    cosetScoreMaximum r P = T.sup' hT (centreScore r P) ∧
      ∃ x, centreScore r P x = cosetScoreMaximum r P ∧ ∀ y, centreScore r P y ≤ cosetScoreMaximum r P := by
  obtain ⟨x,hx,he⟩ := T.exists_mem_eq_sup' hT (centreScore r P)
  have hn : 0 ≤ T.sup' hT (centreScore r P) := he ▸ (centreScore_mem_Icc r hP x).1
  have him (y : X) : centreScore r P y ≤ T.sup' hT (centreScore r P) := by
    by_cases hy : y ∈ T
    · exact Finset.le_sup' _ hy
    · rw [hf y hy]; exact hn
  have hgreat : IsGreatest (range (centreScore r P)) (T.sup' hT (centreScore r P)) :=
    ⟨⟨x,he.symm⟩,fun y hy => by obtain ⟨z,rfl⟩ := hy; exact him z⟩
  have hEq : cosetScoreMaximum r P = T.sup' hT (centreScore r P) := hgreat.csSup_eq
  exact ⟨hEq,⟨x,he.symm.trans hEq.symm,fun y => (him y).trans_eq hEq.symm⟩⟩

omit [IsIsometricSMul G X] in
theorem continuous_cosetScoreMaximum {r a : ℝ} (hr : 0 < r) (o : X)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ)
    (hv : Monotone v) {E : ℝ → ℝ} (hE : Dist E a) (hs : ContDiff ℝ ∞ E) (s : ℝ) :
    Continuous fun u : ℝ => cosetScoreMaximum r ((avg E v b (s+u)).mapDomain (· • o)) := by
  let P := fun u : ℝ => (avg E v b (s+u)).mapDomain (· • o)
  obtain ⟨L,hL⟩ := exists_letters hb
  obtain ⟨T,hT⟩ := centreScore_finite_support hr (L.image (· • o)) h₂
  let U := insert o T
  have hn : U.Nonempty := ⟨o,Finset.mem_insert_self ..⟩
  have he (u : ℝ) : cosetScoreMaximum r (P u) = U.sup' hn (centreScore r (P u)) := by
    apply (cosetScoreMaximum_on_chart r (P u) (isProb_mapDomain (· • o) (avg_prob hb hE hv _)) U hn ?_).1
    intro y hy
    exact hT _ (Finsupp.mapDomain_support.trans (Finset.image_subset_image (avg_support hb hL _ _ _))) y
      (fun h => hy (Finset.mem_insert_of_mem h))
  change Continuous fun u => cosetScoreMaximum r (P u)
  simp_rw [he]
  refine Continuous.finset_sup'_apply hn fun y _ => ?_
  simp_rw [P,centreScore_mapDomain]
  exact ((Sm_lin fun g : G => centreWindow r (g • o) y).comp_map L (fun u => avg E v b (s+u))
    (fun _ => avg_support hb hL _ _ _)
    (avg_smooth hb hs (w := fun _ : ℝ => v) (fun _ => contDiff_const) (contDiff_const.add contDiff_id))).continuous

theorem cosetScoreMaximum_mem_Icc {r : ℝ} (hr : 0 < r) (o : X)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (P : X →₀ ℝ) (hP : IsProb P) :
    cosetScoreMaximum r P ∈ Icc 0 1 := by
  obtain ⟨T,hT⟩ := centreScore_finite_support hr P.support h₂
  obtain ⟨x,hx,_⟩ := (cosetScoreMaximum_on_chart r P hP (insert o T) ⟨o,Finset.mem_insert_self ..⟩
    (fun y hy => hT P Subset.rfl y (fun hh => hy (Finset.mem_insert_of_mem hh)))).2
  exact hx ▸ centreScore_mem_Icc r hP x

theorem norm_cosetGibbs_le_one {r Λ a b c : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (W : X →₀ ℝ) (y : X) :
    ‖cosetGibbs r Λ a b c W y‖ ≤ 1 := by
  have hn := cosetGibbs_nonneg r Λ a b c W y
  rw [Real.norm_of_nonneg hn]
  have hb : 1 ≤ 1+∑ᶠ z, cosetWeight r Λ a b c W z :=
    le_add_of_nonneg_right (finsum_nonneg (cosetWeight_nonneg r Λ a b c W))
  have hterm : cosetWeight r Λ a b c W y ≤ ∑ᶠ z, cosetWeight r Λ a b c W z := by
    by_cases hzero : cosetWeight r Λ a b c W y = 0
    · rw [hzero]; exact finsum_nonneg (cosetWeight_nonneg r Λ a b c W)
    · obtain ⟨T₀,hT₀⟩ := centreScore_finite_support hr W.support h₂
      have hs : Function.support (cosetWeight r Λ a b c W) ⊆ T₀ := fun x hx => by
        by_contra hn
        exact hx (cosetWeight_zero hab ((hT₀ W Subset.rfl x hn).trans_le ha))
      rw [finsum_eq_sum_of_support_subset _ hs]
      exact Finset.single_le_sum (fun x _ => cosetWeight_nonneg r Λ a b c W x) (hs hzero)
  exact (div_le_one (zero_lt_one.trans_le hb)).mpr (hterm.trans (le_add_of_nonneg_left zero_le_one))

theorem norm_localFit_le_one {r Λ : ℝ} (hr : 0 < r)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (P : X →₀ ℝ) (z : X) (h : Option (finiteScoreBall h₆ z)) :
    ‖cosetLocalFit hr Λ h₄ h₆ P z h‖ ≤ 1 := by
  have hp := cosetLocalFit_mem hr Λ h₄ h₆ P z
  rw [Real.norm_of_nonneg (hp.1 h),← hp.2]
  exact Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ _)

theorem norm_intermediateField_le_one {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (P : X →₀ ℝ) (i : X ⊕ (X × Option X)) :
    ‖(CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆).field P i‖ ≤ 1 := by
  cases i with
  | inl y => exact norm_cosetGibbs_le_one hr (by norm_num) (by norm_num) h₂ P y
  | inr j =>
    rcases j with ⟨z,q⟩
    change ‖cosetGibbs r Λ 0.55 0.60 0.65 P z*cosetFitCoordinate hr Λ h₄ h₆ P z q‖ ≤ 1
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (norm_cosetGibbs_le_one hr (by norm_num) (by norm_num) h₂ P z)
      (norm_nonneg _)).trans ?_
    rw [one_mul]
    cases q with
    | none => exact norm_localFit_le_one hr h₄ h₆ P z none
    | some y =>
      by_cases h : y ∈ finiteScoreBall h₆ z
      · simpa only [cosetFitCoordinate,dite_eq_left h] using norm_localFit_le_one hr h₄ h₆ P z (some ⟨y,h⟩)
      · simp [cosetFitCoordinate,h]

def fittedIndexEmbedding {r : ℝ} (T : Finset X) (h₆ : ∀ z : X, (ball z (6*r)).Finite) :
    (T ⊕ FitIndex T h₆) ↪ (X ⊕ (X × Option X)) where
  toFun := Sum.map Subtype.val fun j => (j.1.1,j.2.map Subtype.val)
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
      | inr b => exact (Sum.inl_ne_inr h).elim
    | inr a =>
      cases b with
      | inl b => exact (Sum.inr_ne_inl h).elim
      | inr b =>
        rcases a with ⟨z,q⟩
        rcases b with ⟨z',q'⟩
        have e := Prod.mk.injEq _ _ _ _ |>.mp (Sum.inr.inj h)
        have hz : z = z' := Subtype.ext e.1
        subst z'
        congr 1
        have hq : q = q' := by cases q <;> cases q' <;> simp_all
        exact congrArg (Sigma.mk z) hq

theorem pair_intermediateField_chart {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (T : Finset X) (P Q : X →₀ ℝ)
    (hu : ∀ W ∈ ({P,Q} : Set (X →₀ ℝ)), Function.support (cosetGibbs r Λ 0.70 0.75 0.80 W) ⊆ T)
    (hd : ∀ W ∈ ({P,Q} : Set (X →₀ ℝ)), Function.support (cosetGibbs r Λ 0.55 0.60 0.65 W) ⊆ T) :
    let A : CosetSpatialField G X (X ⊕ (X × Option X)) := CosetSpatialField.intermediateField hr hΛ h₂ h₄ h₆
    let U := fun W (i : T) => cosetGibbs r Λ 0.70 0.75 0.80 W i.1
    let D := fun W (j : FitIndex T h₆) => cosetGibbs r Λ 0.55 0.60 0.65 W j.1.1 *
      cosetLocalFit hr Λ h₄ h₆ W j.1.1 j.2
    let Y := fun W => Sum.elim (U W) (D W)
    pair (cosetSpatialPair r) (A.field P) (A.field Q) =
      ∑ i, ∑ j, mixedPair (fittedCrossPair T h₆) i j*Y P i*Y Q j := by
  dsimp only
  let A : CosetSpatialField G X (X ⊕ (X × Option X)) := CosetSpatialField.intermediateField hr hΛ h₂ h₄ h₆
  let e := fittedIndexEmbedding T h₆
  let B := Finset.univ.map e
  have hsup (W : X →₀ ℝ) (hW : W ∈ ({P,Q} : Set (X →₀ ℝ)))
      (i : X ⊕ (X × Option X)) (hi : i ∉ B) : A.field W i = 0 := by
    cases i with
    | inl y =>
      have h : y ∉ T := fun h => hi (Finset.mem_map.mpr ⟨Sum.inl ⟨y,h⟩,Finset.mem_univ _,rfl⟩)
      exact Function.notMem_support.mp fun hh => h (hu W hW hh)
    | inr j =>
      obtain ⟨z,q⟩ := j
      change cosetGibbs r Λ 0.55 0.60 0.65 W z * cosetFitCoordinate hr Λ h₄ h₆ W z q = 0
      by_cases hz : z ∈ T
      · cases q with
        | none => exact False.elim (hi (Finset.mem_map.mpr
            ⟨Sum.inr ⟨⟨z,hz⟩,none⟩,Finset.mem_univ _,rfl⟩))
        | some x =>
          have hx : x ∉ finiteScoreBall h₆ z := fun h => hi (Finset.mem_map.mpr
            ⟨Sum.inr ⟨⟨z,hz⟩,some ⟨x,h⟩⟩,Finset.mem_univ _,rfl⟩)
          simp only [cosetFitCoordinate,dite_eq_right hx,mul_zero]
      · have hh := Function.notMem_support.mp (fun h => hz (hd W hW h))
        rw [hh,zero_mul]
  have hY (W : X →₀ ℝ) (i : T ⊕ FitIndex T h₆) : A.field W (e i) =
      Sum.elim (fun y : T => cosetGibbs r Λ 0.70 0.75 0.80 W y.1)
        (fun j : FitIndex T h₆ => cosetGibbs r Λ 0.55 0.60 0.65 W j.1.1 *
          cosetLocalFit hr Λ h₄ h₆ W j.1.1 j.2) i := by
    cases i with
    | inl y => rfl
    | inr j =>
      rcases j with ⟨z,q⟩
      cases q with
      | none => rfl
      | some x =>
        change cosetGibbs r Λ 0.55 0.60 0.65 W z.1 * cosetFitCoordinate hr Λ h₄ h₆ W z.1 (some x.1) = _
        rw [cosetFitCoordinate,dite_eq_left x.2]
        rfl
  have hK (i j : T ⊕ FitIndex T h₆) : cosetSpatialPair r (e i) (e j) = mixedPair (fittedCrossPair T h₆) i j := by
    cases i <;> cases j <;> rfl
  change pair (cosetSpatialPair r) (A.field P) (A.field Q) = _
  rw [pair_fin _ _ _ B (hsup P (by simp)) (hsup Q (by simp))]
  simp only [B,Finset.sum_map,hY,hK]

theorem intermediateField_conditional_gain (ν : Measure S) [IsProbabilityMeasure ν]
    {r Λ ε : ℝ} (hr : 0 < r) (hΛ : 0 < Λ) (hε : 0 ≤ ε) (hsmall : ε ≤ 0.70)
    (hstar : Real.exp (-(0.05*Λ)) ≤ ε) (h₂ : ∀ z : X, (ball z (2*r)).Finite)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (hentropy : ∀ z : X, Real.log (1+(ball z (4*r)).ncard)/Λ ≤ ε)
    (hfit : ∀ z : X, (Real.log (2*Fintype.card (finiteScoreBall h₄ z)) +
      Real.log (Fintype.card (Option (finiteScoreBall h₆ z))))/Λ ≤ ε)
    (P : S → X →₀ ℝ) (hP : ∀ s, IsProb (P s)) (T : Finset X)
    (hTu : ∀ s, Function.support (cosetGibbs r Λ 0.70 0.75 0.80 (P s)) ⊆ T)
    (hTd : ∀ s, Function.support (cosetGibbs r Λ 0.55 0.60 0.65 (P s)) ⊆ T)
    (q : S → ℝ) (hq : ∀ s, ∃ x, centreScore r (P s) x = q s ∧ ∀ y, centreScore r (P s) y ≤ q s)
    (qbar : ℝ) (hqbar : ∀ y : T, (∫ s, centreScore r (P s) y.1 ∂ν) ≤ qbar)
    (hφ : Integrable (fun s => max 0 (q s-0.80)) ν)
    (hE : ∀ y : T, Integrable (fun s => centreScore r (P s) y.1) ν)
    (hU : ∀ y : T, Integrable (fun s => cosetGibbs r Λ 0.70 0.75 0.80 (P s) y.1) ν)
    (hD : ∀ j : FitIndex T h₆, Integrable (fun s => cosetGibbs r Λ 0.55 0.60 0.65 (P s) j.1.1 *
      cosetLocalFit hr Λ h₄ h₆ (P s) j.1.1 j.2) ν) :
    let A : CosetSpatialField G X (X ⊕ (X × Option X)) := CosetSpatialField.intermediateField hr hΛ h₂ h₄ h₆
    let Y := fun s => A.field (P s)
    (∫ s, max 0 (q s-0.80) ∂ν)-max 0 (qbar-0.80)-4*ε ≤
      ∫ v, ∫ u, (pair (cosetSpatialPair r) (Y u) (Y u)-pair (cosetSpatialPair r) (Y v) (Y u)) ∂ν ∂ν := by
  dsimp only
  let A : CosetSpatialField G X (X ⊕ (X × Option X)) := CosetSpatialField.intermediateField hr hΛ h₂ h₄ h₆
  let Y := fun s => A.field (P s)
  let U := fun s (y : T) => cosetGibbs r Λ 0.70 0.75 0.80 (P s) y.1
  let D := fun s (j : FitIndex T h₆) => cosetGibbs r Λ 0.55 0.60 0.65 (P s) j.1.1 *
    cosetLocalFit hr Λ h₄ h₆ (P s) j.1.1 j.2
  let V := fun s => Sum.elim (U s) (D s)
  let B := mixedPair (fittedCrossPair T h₆)
  have hV (i : T ⊕ FitIndex T h₆) : Integrable (fun s => V s i) ν := by
    cases i with
    | inl y => exact hU y
    | inr j => exact hD j
  have hm (s : S) (i : T ⊕ FitIndex T h₆) : ‖V s i‖ ≤ (1:ℝ) := by
    cases i with
    | inl y => exact norm_cosetGibbs_le_one hr (by norm_num) (by norm_num) h₂ (P s) y.1
    | inr j =>
      change ‖cosetGibbs r Λ 0.55 0.60 0.65 (P s) j.1.1 * cosetLocalFit hr Λ h₄ h₆ (P s) j.1.1 j.2‖ ≤ _
      rw [norm_mul]
      have hD₀ : ‖cosetGibbs r Λ 0.55 0.60 0.65 (P s) j.1.1‖ ≤ 1 :=
        norm_cosetGibbs_le_one hr (by norm_num) (by norm_num) h₂ (P s) j.1.1
      exact (mul_le_mul_of_nonneg_right hD₀ (norm_nonneg _)).trans
        (by simpa only [one_mul] using norm_localFit_le_one hr h₄ h₆ (P s) j.1.1 j.2)
  have hp (v u : S) : pair (cosetSpatialPair r) (Y v) (Y u) = ∑ i, ∑ j, B i j*V v i*V u j := by
    apply pair_intermediateField_chart (G := G) hr hΛ h₂ h₄ h₆ T (P v) (P u)
    · intro W hW
      rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hW : W = P v ∨ W = P u) with rfl|rfl
      · exact hTu v
      · exact hTu u
    · intro W hW
      rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hW : W = P v ∨ W = P u) with rfl|rfl
      · exact hTd v
      · exact hTd u
  change _ ≤ ∫ v, ∫ u, (pair (cosetSpatialPair r) (Y u) (Y u)-pair (cosetSpatialPair r) (Y v) (Y u)) ∂ν ∂ν
  simp_rw [hp]
  rw [integral_layerPair_gap ν B V hV hm]
  exact fittedField_integral_variance ν hr hΛ hε hsmall hstar h₂ h₄ h₆ hentropy hfit P hP T
    hTu hTd q hq qbar hqbar hφ hE hU hD

end Bost.LocallyCompact
