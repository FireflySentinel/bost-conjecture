module

public import Bost.LocallyCompact.PositionMatching

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.Proper.Layers

variable {X : Type*}

def rankValue (L : Layers X) (k : ℕ) : ℝ :=
  ∑ D ∈ L.sets.filter (fun D => k ≤ D.card), L.weight D

theorem rankValue_nonneg (L : Layers X) (k : ℕ) : 0 ≤ L.rankValue k :=
  Finset.sum_nonneg fun D _ => L.nn D

private theorem exists_set_le_rankValue (L : Layers X) {k : ℕ} (h : 0 < L.rankValue k) :
    ∃ D : Finset X, k ≤ D.card ∧ ∀ a ∈ D, L.rankValue k ≤ L.profile a := by
  let S := L.sets.filter (fun D => k ≤ D.card)
  have hS : S.Nonempty := by
    by_contra hs
    have he := Finset.not_nonempty_iff_eq_empty.mp hs
    change 0 < ∑ E ∈ S, L.weight E at h
    simp [he] at h
  obtain ⟨D,hD,hmin⟩ := Finset.exists_min_image S Finset.card hS
  refine ⟨D,(Finset.mem_filter.mp hD).2,fun a ha => ?_⟩
  change (∑ E ∈ S, L.weight E) ≤ L.profile a
  have haE (E : Finset X) (hE : E ∈ S) : a ∈ E :=
    L.below (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hE).1 (hmin E hE) ha
  unfold profile
  calc
    ∑ E ∈ S, L.weight E = ∑ E ∈ S, (if a ∈ E then L.weight E else 0) :=
      Finset.sum_congr rfl fun E hE => (ite_eq_left (haE E hE)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun E _ _ => ite_nonneg (L.nn E) le_rfl)

private theorem exists_mem_profile_le_rankValue (L : Layers X) {k : ℕ} (hk : 0 < k)
    {D : Finset X} (hD : k ≤ D.card) : ∃ a ∈ D, L.profile a ≤ L.rankValue k := by
  let S := L.sets.filter (fun E => E.card < k)
  have hmiss : ∃ a ∈ D, ∀ E ∈ S, a ∉ E := by
    rcases S.eq_empty_or_nonempty with he | hn
    · obtain ⟨a,ha⟩ := Finset.card_pos.mp (hk.trans_le hD)
      exact ⟨a,ha,by simp [he]⟩
    · obtain ⟨K,hK,hmax⟩ := Finset.exists_max_image S Finset.card hn
      have hlt := (Finset.mem_filter.mp hK).2.trans_le hD
      obtain ⟨a,ha,haK⟩ := Finset.not_subset.mp (fun h => hlt.not_ge (Finset.card_le_card h))
      exact ⟨a,ha,fun E hE haE => haK
        (L.below (Finset.mem_filter.mp hE).1 (Finset.mem_filter.mp hK).1 (hmax E hE) haE)⟩
  obtain ⟨a,ha,hm⟩ := hmiss
  refine ⟨a,ha,?_⟩
  unfold profile rankValue
  calc
    _ = ∑ E ∈ L.sets.filter (fun E => k ≤ E.card), (if a ∈ E then L.weight E else 0) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro E hE hN
      refine ite_eq_right (hm E (Finset.mem_filter.mpr ⟨hE,?_⟩))
      exact Nat.lt_of_not_ge fun h => hN (Finset.mem_filter.mpr ⟨hE,h⟩)
    _ ≤ _ := Finset.sum_le_sum (fun E _ => by
      split
      · exact le_rfl
      · exact L.nn E)

theorem rankValue_le_of_profile_le (L M : Layers X) {k : ℕ} (hk : 0 < k) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ a, L.profile a ≤ M.profile a + ε) :
    L.rankValue k ≤ M.rankValue k + ε := by
  by_cases hp : 0 < L.rankValue k
  · obtain ⟨D,hD,hd⟩ := L.exists_set_le_rankValue hp
    obtain ⟨a,ha,hM⟩ := M.exists_mem_profile_le_rankValue hk hD
    exact (hd a ha).trans ((h a).trans (add_le_add_left hM _))
  · exact (not_lt.mp hp).trans (add_nonneg (M.rankValue_nonneg k) hε)

theorem abs_rankValue_sub_le (L M : Layers X) {k : ℕ} (hk : 0 < k) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ a, |L.profile a - M.profile a| ≤ ε) :
    |L.rankValue k - M.rankValue k| ≤ ε := by
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  have hrev := M.rankValue_le_of_profile_le L hk hε (fun a => by linarith [(abs_le.mp (h a)).1])
  have hfwd := L.rankValue_le_of_profile_le M hk hε (fun a => by linarith [(abs_le.mp (h a)).2])
  exact ⟨by linarith, by linarith⟩

def rankGap (L : Layers X) (j : ℕ) : ℝ := j * (L.rankValue j - L.rankValue (j+1))

theorem abs_rankGap_sub_le (L M : Layers X) {j : ℕ} (hj : 0 < j) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ a, |L.profile a - M.profile a| ≤ ε) :
    |L.rankGap j - M.rankGap j| ≤ 2 * j * ε := by
  have h₁ := abs_le.mp (L.abs_rankValue_sub_le M hj hε h)
  have h₂ := abs_le.mp (L.abs_rankValue_sub_le M (Nat.zero_lt_succ j) hε h)
  unfold rankGap
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
  have hle : |L.rankValue j - L.rankValue (j+1) - (M.rankValue j - M.rankValue (j+1))| ≤ 2 * ε :=
    abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩
  exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg j)).trans_eq (by ring)

theorem rankGap_eq_sum (L : Layers X) (j : ℕ) :
    L.rankGap j = ∑ D ∈ L.sets.filter (fun D => D.card = j), (D.card : ℝ) * L.weight D := by
  let E := L.sets.filter (fun D => D.card = j)
  let F := L.sets.filter (fun D => j + 1 ≤ D.card)
  have hE : Disjoint E F := by
    rw [Finset.disjoint_left]
    intro D he hf
    have he' := (Finset.mem_filter.mp he).2
    have hf' := (Finset.mem_filter.mp hf).2
    omega
  have hs : L.sets.filter (fun D => j ≤ D.card) = E ∪ F := by
    ext D
    simp only [E,F,Finset.mem_union,Finset.mem_filter]
    constructor
    · intro ⟨hm,hD⟩
      rcases Nat.eq_or_lt_of_le hD with h | h
      · exact Or.inl ⟨hm,h.symm⟩
      · exact Or.inr ⟨hm,h⟩
    · rintro (⟨hm,h⟩ | ⟨hm,h⟩)
      · exact ⟨hm,h.ge⟩
      · exact ⟨hm,(Nat.le_succ j).trans h⟩
  unfold rankGap rankValue
  rw [hs, Finset.sum_union hE, add_sub_cancel_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D hD
  rw [(Finset.mem_filter.mp hD).2]

theorem rankGap_nonneg (L : Layers X) (j : ℕ) : 0 ≤ L.rankGap j := by
  rw [rankGap_eq_sum]
  exact Finset.sum_nonneg fun D _ => mul_nonneg (Nat.cast_nonneg _) (L.nn D)

theorem exists_rank_of_rankGap_pos (L : Layers X) {j : ℕ} (h : 0 < L.rankGap j) :
    ∃ D ∈ L.sets, D.card = j := by
  by_contra hn
  have hE : (L.sets.filter (fun D => D.card = j)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro D hD
    exact hn ⟨D, (Finset.mem_filter.mp hD).1, (Finset.mem_filter.mp hD).2⟩
  rw [rankGap_eq_sum, hE, Finset.sum_empty] at h
  exact (lt_irrefl _ h)

theorem rankGap_eq_weight (L : Layers X) {D : Finset X} (hD : D ∈ L.sets) :
    L.rankGap D.card = (D.card : ℝ) * L.weight D := by
  rw [rankGap_eq_sum]
  have hm : D ∈ L.sets.filter (fun E => E.card = D.card) := Finset.mem_filter.mpr ⟨hD,rfl⟩
  apply Finset.sum_eq_single_of_mem D hm
  intro E hE hNE
  obtain ⟨he,hcard⟩ := Finset.mem_filter.mp hE
  exact (hNE (Finset.Subset.antisymm (L.below he hD hcard.le) (L.below hD he hcard.ge))).elim

theorem sum_rankGap_probability (x : EFin X) {m : ℕ} (hm : x.val.support.ncard ≤ m) :
    ∑ j ∈ Finset.Icc 1 m, (probabilityLayers x).rankGap j = 1 := by
  simp_rw [rankGap_eq_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun D hD => ?_).trans (probabilityLayers_mass x)
  have hcard : D.card ∈ Finset.Icc 1 m :=
    Finset.mem_Icc.mpr ⟨(probabilityLayers x).inhabited D hD |>.card_pos,
      (probabilityLayers_rank_le x hD).trans hm⟩
  rw [Finset.sum_eq_single_of_mem D.card hcard]
  · rw [ite_eq_left rfl]
  · intro i _ hi
    rw [ite_eq_right (Ne.symm hi)]

def rankLabel (L : Layers X) (j : ℕ) : Finset X :=
  if h : 0 < L.rankGap j then (L.exists_rank_of_rankGap_pos h).choose else ∅

theorem rankLabel_mem (L : Layers X) {j : ℕ} (h : 0 < L.rankGap j) :
    L.rankLabel j ∈ L.sets := by
  rw [rankLabel, dite_eq_left h]
  exact (L.exists_rank_of_rankGap_pos h).choose_spec.1

theorem rankLabel_card (L : Layers X) {j : ℕ} (h : 0 < L.rankGap j) :
    (L.rankLabel j).card = j := by
  rw [rankLabel, dite_eq_left h]
  exact (L.exists_rank_of_rankGap_pos h).choose_spec.2

theorem rankGap_eq_rankLabel_weight (L : Layers X) {j : ℕ} (h : 0 < L.rankGap j) :
    L.rankGap j = j * L.weight (L.rankLabel j) := by
  simpa only [L.rankLabel_card h] using L.rankGap_eq_weight (L.rankLabel_mem h)

theorem not_mem_all_windows_of_le (x : EFin X) {m : ℕ} (hm : x.val.support.ncard ≤ m)
    {δ : ℝ} (hδ : (m : ℝ) * δ = 1 / 20) (t : ℕ → ℝ)
    (ht : ∀ j ∈ Finset.Icc 1 m, t j ≤ 6 * δ) :
    ¬ ∀ j ∈ Finset.Icc 1 m, |t j - (probabilityLayers x).rankGap j| < 3 * δ := by
  intro h
  have he (j : ℕ) (hj : j ∈ Finset.Icc 1 m) :
      (probabilityLayers x).rankGap j ≤ 9 * δ := by
    linarith [(abs_lt.mp (h j hj)).1, ht j hj]
  have hs := Finset.sum_le_sum he
  rw [sum_rankGap_probability x hm, Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega,
    nsmul_eq_mul] at hs
  nlinarith

end Bost.Proper.Layers
