module

public import Bost.LieQuotient.Defs
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason

variable {G : Type*} [Group G]

noncomputable def escapeNorm (U : Set G) (g : G) : ℝ :=
  sInf ((fun n : ℕ => ((n : ℝ) + 1)⁻¹) '' {n : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ n → g ^ k ∈ U})

theorem escapeNorm_bddBelow (U : Set G) (g : G) :
    BddBelow ((fun n : ℕ => ((n : ℝ) + 1)⁻¹) '' {n : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ n → g ^ k ∈ U}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, -, rfl⟩
  positivity

theorem escapeNorm_set_nonempty (U : Set G) (g : G) :
    ((fun n : ℕ => ((n : ℝ) + 1)⁻¹) '' {n : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ n → g ^ k ∈ U}).Nonempty :=
  ⟨_, 0, fun k hk hk0 => absurd (hk.trans hk0) (by norm_num), rfl⟩

theorem escapeNorm_nonneg (U : Set G) (g : G) : 0 ≤ escapeNorm U g := by
  apply Real.sInf_nonneg
  rintro _ ⟨n, -, rfl⟩
  positivity

theorem escapeNorm_le {U : Set G} {g : G} {n : ℕ} (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → g ^ k ∈ U) :
    escapeNorm U g ≤ ((n : ℝ) + 1)⁻¹ :=
  csInf_le (escapeNorm_bddBelow U g) ⟨n, h, rfl⟩

theorem escapeNorm_le_one (U : Set G) (g : G) : escapeNorm U g ≤ 1 := by
  have := escapeNorm_le (U := U) (g := g) (n := 0) (fun k hk hk0 => by omega)
  simpa using this

theorem le_escapeNorm {U : Set G} {g : G} {m : ℕ} (hm : 1 ≤ m) (h : g ^ m ∉ U) :
    (m : ℝ)⁻¹ ≤ escapeNorm U g := by
  apply le_csInf (escapeNorm_set_nonempty U g)
  rintro _ ⟨n, hn, rfl⟩
  have hnm : n + 1 ≤ m := by
    by_contra hc
    exact h (hn m hm (by omega))
  exact inv_anti₀ (by positivity) (by exact_mod_cast hnm)

theorem escapeNorm_inv {U : Set G} (hU : U⁻¹ = U) (g : G) : escapeNorm U g⁻¹ = escapeNorm U g := by
  have key : ∀ x : G, x⁻¹ ∈ U ↔ x ∈ U := fun x => by rw [← Set.mem_inv, hU]
  simp only [escapeNorm, inv_pow, key]

theorem escapeNorm_eq_zero_of_forall {U : Set G} {g : G} (h : ∀ k : ℕ, 1 ≤ k → g ^ k ∈ U) :
    escapeNorm U g = 0 := by
  refine le_antisymm ?_ (escapeNorm_nonneg U g)
  by_contra hc
  push Not at hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  have := escapeNorm_le (U := U) (g := g) (n := n) fun k hk _ => h k hk
  rw [one_div] at hn
  linarith

theorem escapeNorm_one {U : Set G} (h1 : (1 : G) ∈ U) : escapeNorm U 1 = 0 :=
  escapeNorm_eq_zero_of_forall fun k _ => by rwa [one_pow]

theorem exists_pow_notMem_of_escapeNorm_pos {U : Set G} {g : G} (h : 0 < escapeNorm U g) :
    ∃ m : ℕ, 1 ≤ m ∧ g ^ m ∉ U := by
  by_contra hc
  push Not at hc
  rw [escapeNorm_eq_zero_of_forall hc] at h
  exact lt_irrefl _ h

theorem mem_of_escapeNorm_lt_one {U : Set G} {g : G} (h : escapeNorm U g < 1) : g ∈ U := by
  by_contra hg
  have := le_escapeNorm (U := U) (m := 1) le_rfl (by rwa [pow_one])
  simp only [Nat.cast_one, inv_one] at this
  linarith

theorem zpowers_subset_of_forall {S : Set G} (h1 : (1 : G) ∈ S) {g : G}
    (h : ∀ k : ℕ, 1 ≤ k → g ^ k ∈ S ∩ S⁻¹) : ((Subgroup.zpowers g : Subgroup G) : Set G) ⊆ S := by
  intro x hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h1
    · exact (h n hn).1
  · rw [zpow_neg, zpow_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h1
    · exact Set.mem_inv.1 (h n hn).2

theorem eq_one_of_forall_pow_mem {S : Set G} (hS : ∀ H : Subgroup G, (H : Set G) ⊆ S → H = ⊥)
    (h1 : (1 : G) ∈ S) {g : G} (h : ∀ k : ℕ, 1 ≤ k → g ^ k ∈ S ∩ S⁻¹) : g = 1 :=
  Subgroup.zpowers_eq_bot.1 (hS _ (zpowers_subset_of_forall h1 h))

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_nhds_escapeNorm_le {U : Set G} (hU : U ∈ 𝓝 (1 : G)) (m : ℕ) :
    ∃ V ∈ 𝓝 (1 : G), ∀ g ∈ V, escapeNorm U g ≤ ((m : ℝ) + 1)⁻¹ := by
  have hk : ∀ k : ℕ, ∀ᶠ g in 𝓝 (1 : G), g ^ k ∈ U := by
    intro k
    have : Tendsto (fun g : G => g ^ k) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_pow k).tendsto (1 : G)
    exact this hU
  have hall : ∀ᶠ g in 𝓝 (1 : G), ∀ k ∈ Finset.range (m + 1), g ^ k ∈ U :=
    (eventually_all_finset _).2 fun k _ => hk k
  exact ⟨{g | ∀ k ∈ Finset.range (m + 1), g ^ k ∈ U}, hall,
    fun g hg => escapeNorm_le fun k _ hkm => hg k (Finset.mem_range.2 (by omega))⟩

variable [LocallyCompactSpace G] [T2Space G]

theorem exists_nhds_pow_mem_imp (h : NoSmallSubgroups G) :
    ∃ W₀ ∈ 𝓝 (1 : G), ∀ V ∈ 𝓝 (1 : G), ∃ N : ℕ, 1 ≤ N ∧
      ∀ g : G, (∀ k : ℕ, 1 ≤ k → k ≤ N → g ^ k ∈ W₀) → g ∈ V := by
  obtain ⟨S, hS, hS'⟩ := h
  obtain ⟨W₀, hW₀, hW₀S, hW₀c⟩ := local_compact_nhds (inter_mem hS (inv_mem_nhds_one G hS))
  refine ⟨W₀, hW₀, fun V hV => ?_⟩
  by_contra hc
  push Not at hc
  let t : ℕ → Set G := fun N =>
    {g | ∀ k : ℕ, 1 ≤ k → k ≤ N + 1 → g ^ k ∈ W₀} ∩ (interior V)ᶜ
  have hcl : ∀ N, IsClosed (t N) := by
    intro N
    refine IsClosed.inter ?_ isOpen_interior.isClosed_compl
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      hW₀c.isClosed.preimage (continuous_pow k)
  have hne : ∀ N, (t N).Nonempty := by
    intro N
    obtain ⟨g, hg, hgV⟩ := hc (N + 1) (by omega)
    exact ⟨g, hg, fun hi => hgV (interior_subset hi)⟩
  have hsub : ∀ N, t (N + 1) ⊆ t N :=
    fun N g hg => ⟨fun k hk1 hk2 => hg.1 k hk1 (by omega), hg.2⟩
  have hc0 : IsCompact (t 0) :=
    hW₀c.of_isClosed_subset (hcl 0) fun g hg => by simpa using hg.1 1 le_rfl (by omega)
  obtain ⟨g, hg⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hsub hne hc0 hcl
  rw [mem_iInter] at hg
  have hg1 : g = 1 := eq_one_of_forall_pow_mem hS' (mem_of_mem_nhds hS)
    fun k hk => hW₀S ((hg k).1 k hk (by omega))
  subst hg1
  exact (hg 0).2 (mem_interior_iff_mem_nhds.2 hV)

theorem exists_nhds_escapeNorm_comparable (h : NoSmallSubgroups G) :
    ∃ W₀ ∈ 𝓝 (1 : G), ∀ U ⊆ W₀, ∀ V ∈ 𝓝 (1 : G),
      ∃ K : ℝ, 0 < K ∧ ∀ g, escapeNorm V g ≤ K * escapeNorm U g := by
  obtain ⟨W₀, hW₀, hW⟩ := exists_nhds_pow_mem_imp h
  refine ⟨W₀, hW₀, fun U hU V hV => ?_⟩
  obtain ⟨N, hN1, hN⟩ := hW V hV
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  refine ⟨N, hNpos, fun g => ?_⟩
  rw [← div_le_iff₀' hNpos]
  apply le_csInf (escapeNorm_set_nonempty U g)
  rintro _ ⟨n, hn, rfl⟩
  rw [div_le_iff₀' hNpos]
  have hp : ∀ j : ℕ, 1 ≤ j → j ≤ n / N → g ^ j ∈ V := by
    intro j hj1 hj2
    apply hN
    intro i hi1 hi2
    rw [← pow_mul]
    apply hU
    apply hn
    · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    · calc j * i ≤ (n / N) * N := Nat.mul_le_mul hj2 hi2
        _ ≤ n := Nat.div_mul_le_self n N
  have h2 : (n : ℝ) + 1 ≤ N * (((n / N : ℕ) : ℝ) + 1) := by
    have := Nat.succ_le_of_lt (Nat.lt_mul_div_succ n (show 0 < N by omega))
    exact_mod_cast this
  calc escapeNorm V g ≤ (((n / N : ℕ) : ℝ) + 1)⁻¹ := escapeNorm_le hp
    _ = N * (N * (((n / N : ℕ) : ℝ) + 1))⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
    _ ≤ N * ((n : ℝ) + 1)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ hNpos.le
      exact inv_anti₀ (by positivity) h2

end Bost.LieQuotient.Gleason
