module

public import Bost.LocallyCompact.CosetGibbs
public import Bost.LocallyCompact.CosetSpatialField

@[expose] public section

noncomputable section
open Set Metric
open scoped ContDiff

namespace Bost.LocallyCompact

open Bost.An

variable {X : Type*} [PseudoMetricSpace X]

def cosetWeight (r Λ a b c : ℝ) (P : X →₀ ℝ) (y : X) : ℝ :=
  (scoreCutoff a b (centreScore r P y))^2 * Real.exp (Λ*(centreScore r P y-c))

def cosetGibbs (r Λ a b c : ℝ) (P : X →₀ ℝ) (y : X) : ℝ :=
  cosetWeight r Λ a b c P y / (1+∑ᶠ z, cosetWeight r Λ a b c P z)

theorem cosetWeight_nonneg (r Λ a b c : ℝ) (P : X →₀ ℝ) (y : X) :
    0 ≤ cosetWeight r Λ a b c P y := mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)

theorem cosetGibbs_nonneg (r Λ a b c : ℝ) (P : X →₀ ℝ) (y : X) :
    0 ≤ cosetGibbs r Λ a b c P y := div_nonneg (cosetWeight_nonneg r Λ a b c P y)
  (by linarith [finsum_nonneg (cosetWeight_nonneg r Λ a b c P)])

theorem cosetWeight_zero {r Λ a b c : ℝ} (hab : a < b) {P : X →₀ ℝ} {y : X}
    (h : centreScore r P y ≤ a) : cosetWeight r Λ a b c P y = 0 := by
  simp [cosetWeight,scoreCutoff_eq_zero hab h]

theorem cosetGibbs_positive_score {r Λ a b c : ℝ} (hab : a < b) {P : X →₀ ℝ} {y : X}
    (h : cosetGibbs r Λ a b c P y ≠ 0) : a < centreScore r P y := by
  by_contra! hl
  exact h (by simp [cosetGibbs,cosetWeight_zero hab hl])

theorem cosetGibbs_sum_le_one (r Λ a b c : ℝ) (P : X →₀ ℝ) :
    (∑ᶠ y, cosetGibbs r Λ a b c P y) ≤ 1 := by
  unfold cosetGibbs
  let total := ∑ᶠ z, cosetWeight r Λ a b c P z
  have h : 0 ≤ total := finsum_nonneg (cosetWeight_nonneg r Λ a b c P)
  change (∑ᶠ y, cosetWeight r Λ a b c P y / (1+total)) ≤ _
  simp_rw [div_eq_mul_inv]
  rw [← finsum_mul,← div_eq_mul_inv]
  exact (div_le_one (by positivity : 0 < 1+total)).mpr (by linarith)

theorem cosetGibbs_finset_eq {r Λ a b c : ℝ} (P : X →₀ ℝ) (S : Finset X)
    (hS : Function.support (cosetWeight r Λ a b c P) ⊆ S) (y : S) :
    cosetGibbs r Λ a b c P y = gibbsProbability Λ c
      (fun z : S => scoreCutoff a b (centreScore r P z)) (fun z : S => centreScore r P z) (.inr y) := by
  unfold cosetGibbs gibbsProbability gibbsNormalizer
  rw [finsum_eq_sum_of_support_subset _ hS, Fintype.sum_sum_type]
  simp only [gibbsRaw,Fintype.sum_unique]
  change cosetWeight r Λ a b c P y / (1+∑ i ∈ S, cosetWeight r Λ a b c P i) =
    cosetWeight r Λ a b c P y / (1+∑ i : S, cosetWeight r Λ a b c P i)
  rw [Finset.sum_coe_sort (f := cosetWeight r Λ a b c P)]

theorem cosetGibbs_upper_moment {r Λ : ℝ} (hΛ : 0 < Λ) (P : X →₀ ℝ)
    (S : Finset X) (hS : Function.support (cosetWeight r Λ 0.70 0.75 0.80 P) ⊆ S)
    (x : X) (hx : x ∈ S) :
    max 0 (centreScore r P x-0.80)-Real.log (Fintype.card (Unit ⊕ S))/Λ ≤
      ∑ᶠ y, cosetGibbs r Λ 0.70 0.75 0.80 P y*(centreScore r P y-0.80) := by
  have hsup : Function.support
      (fun y => cosetGibbs r Λ 0.70 0.75 0.80 P y * (centreScore r P y-0.80)) ⊆ S := by
    intro y hy
    exact hS (fun h => hy (by simp [cosetGibbs,h]))
  rw [finsum_eq_sum_of_support_subset _ hsup, ← Finset.sum_coe_sort]
  simp_rw [cosetGibbs_finset_eq P S hS]
  exact upper_gibbs_moment hΛ (fun y : S => centreScore r P y.1) ⟨⟨x,hx⟩,rfl⟩

theorem cosetGibbs_lower_mass {r Λ : ℝ} (hΛ : 0 < Λ) (P : X →₀ ℝ)
    (S : Finset X) (hS : Function.support (cosetWeight r Λ 0.55 0.60 0.65 P) ⊆ S)
    (x : X) (hx : 0.70 < centreScore r P x) :
    1-Real.exp (-(0.05*Λ)) ≤ ∑ᶠ y, cosetGibbs r Λ 0.55 0.60 0.65 P y := by
  have hsup : Function.support (cosetGibbs r Λ 0.55 0.60 0.65 P) ⊆ S := by
    intro y hy
    exact hS (fun h => hy (by simp [cosetGibbs,h]))
  have hxS : x ∈ S := hS (by
    change cosetWeight r Λ 0.55 0.60 0.65 P x ≠ 0
    simp [cosetWeight,scoreCutoff_eq_one (show (0.55:ℝ) < 0.60 by norm_num)
      (show 0.60 ≤ centreScore r P x by linarith), Real.exp_ne_zero])
  rw [finsum_eq_sum_of_support_subset _ hsup, ← Finset.sum_coe_sort]
  simp_rw [cosetGibbs_finset_eq P S hS]
  exact lower_gibbs_mass (i := ⟨x,hxS⟩) hΛ (fun y : S => centreScore r P y.1) hx

theorem cosetWeight_support_ball {r Λ a b c : ℝ} (hr : 0 < r) (ha : 1/2 ≤ a) (hab : a < b)
    (P : X →₀ ℝ) (hP : IsProb P) (x : X) (hx : 1/2 < centreScore r P x) :
    Function.support (cosetWeight r Λ a b c P) ⊆ ball x (4*r) := by
  intro y hy
  have h : a < centreScore r P y := by
    by_contra! h
    exact hy (cosetWeight_zero hab h)
  exact centreScore_centres_close hr P hP.1 hP.2 (ha.trans_lt h) hx

theorem cosetGibbs_upper_moment_uniform {r Λ ε : ℝ} (hr : 0 < r) (hΛ : 0 < Λ) (hε : 0 ≤ ε)
    (hfinite : ∀ z : X, (ball z (4*r)).Finite)
    (hentropy : ∀ z : X, Real.log (1+(ball z (4*r)).ncard)/Λ ≤ ε)
    (P : X →₀ ℝ) (hP : IsProb P) (x : X) (hx : ∀ y, centreScore r P y ≤ centreScore r P x) :
    max 0 (centreScore r P x-0.80)-ε ≤
      ∑ᶠ y, cosetGibbs r Λ 0.70 0.75 0.80 P y*(centreScore r P y-0.80) := by
  by_cases h : (0.70:ℝ) < centreScore r P x
  · let T := (hfinite x).toFinset
    have hT : Function.support (cosetWeight r Λ 0.70 0.75 0.80 P) ⊆ T := by
      intro y hy
      exact (hfinite x).mem_toFinset.mpr
        (cosetWeight_support_ball hr (by norm_num) (by norm_num) P hP x (by linarith) hy)
    have hxT : x ∈ T := (hfinite x).mem_toFinset.mpr (mem_ball_self (by positivity))
    have hcard : (Fintype.card (Unit ⊕ T) : ℝ) = 1+(ball x (4*r)).ncard := by
      rw [Fintype.card_sum,Fintype.card_unit,Nat.cast_add,Nat.cast_one,Fintype.card_coe,
        ncard_eq_toFinset_card _ (hfinite x)]
    have he := cosetGibbs_upper_moment hΛ P T hT x hxT
    exact (sub_le_sub_left (by simpa only [hcard] using hentropy x) _).trans he
  · have hzero (y : X) : cosetGibbs r Λ 0.70 0.75 0.80 P y = 0 := by
      simp [cosetGibbs,cosetWeight_zero (by norm_num : (0.70:ℝ)<0.75) ((hx y).trans (le_of_not_gt h))]
    simp only [hzero,zero_mul,finsum_zero]
    rw [max_eq_left (by linarith [le_of_not_gt h])]
    linarith

theorem centreScore_smooth_coords (r : ℝ) (S : Finset X) (z : X) :
    ContDiff ℝ ∞ fun u : S → ℝ => centreScore r (emb S u) z := by
  have he (u : S → ℝ) : centreScore r (emb S u) z = ∑ i : S, u i * centreWindow r i.val z := by
    let L := Finsupp.linearCombination ℝ (fun x : X => centreWindow r x z)
    change L (∑ i : S, Finsupp.single i.val (u i)) = _
    rw [map_sum]
    simp only [L,Finsupp.linearCombination_single,smul_eq_mul]
  simp_rw [he]
  exact ContDiff.sum fun i _ => (contDiff_apply (𝕜 := ℝ) (fun _ : S => ℝ) i).mul contDiff_const

theorem cosetGibbs_smooth {r Λ a b c : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b)
    (hfinite : ∀ x : X, (ball x (2*r)).Finite) (S : Finset X) (y : X) :
    ContDiff ℝ ∞ fun u : S → ℝ => cosetGibbs r Λ a b c (emb S u) y := by
  have hscore := centreScore_smooth_coords r S
  have hraw (z : X) : ContDiff ℝ ∞ fun u : S → ℝ => cosetWeight r Λ a b c (emb S u) z := by
    unfold cosetWeight scoreCutoff
    exact ((Real.smoothTransition.contDiff.comp ((hscore z).sub contDiff_const |>.div_const _)).pow 2).mul
      (contDiff_const.mul ((hscore z).sub contDiff_const)).exp
  obtain ⟨T,hT⟩ := centreScore_finite_support hr S hfinite
  have hEmb (u : S → ℝ) : (emb S u).support ⊆ S := by
    classical
    intro x hx
    by_contra h
    apply Finsupp.mem_support_iff.mp hx
    simp only [emb,Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (fun he => h (he ▸ j.property))
  have he (u : S → ℝ) : (∑ᶠ z, cosetWeight r Λ a b c (emb S u) z) =
      ∑ z ∈ T, cosetWeight r Λ a b c (emb S u) z := by
    classical
    apply finsum_eq_sum_of_support_subset
    intro z hz
    by_contra h
    exact hz (cosetWeight_zero hab
      ((hT (emb S u) (hEmb u) z h).trans_le ha))
  unfold cosetGibbs
  refine (hraw y).div (contDiff_const.add ?_) (fun u => ne_of_gt ?_)
  · simp_rw [he]
    exact ContDiff.sum fun z _ => hraw z
  · exact add_pos_of_pos_of_nonneg zero_lt_one (finsum_nonneg (cosetWeight_nonneg r Λ a b c (emb S u)))

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

theorem cosetGibbs_smul (r Λ a b c : ℝ) (g : G) (P : X →₀ ℝ) (y : X) :
    cosetGibbs r Λ a b c (P.mapDomain (g • ·)) (g • y) = cosetGibbs r Λ a b c P y := by
  unfold cosetGibbs
  have he (x : X) : cosetWeight r Λ a b c (P.mapDomain (g • ·)) (g • x) = cosetWeight r Λ a b c P x := by
    rw [cosetWeight,centreScore_smul,cosetWeight]
  rw [he, ← finsum_comp_equiv (MulAction.toPerm g)]
  simp only [MulAction.toPerm_apply,he]

def CosetSpatialField.gibbsField {r Λ a b c : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b)
    (hfinite : ∀ x : X, (ball x (2*r)).Finite) : CosetSpatialField G X X where
  field := cosetGibbs r Λ a b c
  equivariant := cosetGibbs_smul r Λ a b c
  finite S := by
    obtain ⟨T,hT⟩ := centreScore_finite_support hr S hfinite
    exact ⟨T,fun P hP y hy => by simp [cosetGibbs,cosetWeight_zero hab ((hT P hP y hy).trans_le ha)]⟩
  smooth y S := cosetGibbs_smooth hr ha hab hfinite S y
  nonneg P _ := cosetGibbs_nonneg r Λ a b c P

end Bost.LocallyCompact
