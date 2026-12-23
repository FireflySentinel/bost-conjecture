module

public import Bost.LieQuotient.Gleason.Norm
public import Bost.LieQuotient.Gleason.Bootstrap

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason

section ChainNorm

variable {G : Type*} [Group G]

noncomputable def chainNorm (U : Set G) (g : G) : ℝ :=
  sInf ((fun l : List G => (l.map (escapeNorm U)).sum) '' {l | l.prod = g})

theorem chainNorm_sum_nonneg (U : Set G) (l : List G) : 0 ≤ (l.map (escapeNorm U)).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact escapeNorm_nonneg U y

theorem chainNorm_le_sum (U : Set G) {g : G} {l : List G} (hl : l.prod = g) :
    chainNorm U g ≤ (l.map (escapeNorm U)).sum :=
  csInf_le ⟨0, by rintro _ ⟨l, -, rfl⟩; exact chainNorm_sum_nonneg U l⟩ ⟨l, hl, rfl⟩

theorem le_chainNorm (U : Set G) (g : G) {c : ℝ}
    (h : ∀ l : List G, l.prod = g → c ≤ (l.map (escapeNorm U)).sum) : c ≤ chainNorm U g :=
  le_csInf ⟨_, [g], by simp, rfl⟩ (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)

theorem chainNorm_nonneg (U : Set G) (g : G) : 0 ≤ chainNorm U g :=
  le_chainNorm U g fun l _ => chainNorm_sum_nonneg U l

theorem chainNorm_le_escapeNorm (U : Set G) (g : G) : chainNorm U g ≤ escapeNorm U g := by
  simpa using chainNorm_le_sum U (l := [g]) (by simp)

theorem chainNorm_one (U : Set G) : chainNorm U 1 = 0 :=
  le_antisymm (by simpa using chainNorm_le_sum U (l := []) (by simp)) (chainNorm_nonneg U 1)

theorem chainNorm_mul_le (U : Set G) (g h : G) :
    chainNorm U (g * h) ≤ chainNorm U g + chainNorm U h := by
  have key : ∀ l₁ l₂ : List G, l₁.prod = g → l₂.prod = h →
      chainNorm U (g * h) ≤ (l₁.map (escapeNorm U)).sum + (l₂.map (escapeNorm U)).sum := by
    intro l₁ l₂ h₁ h₂
    simpa using chainNorm_le_sum U (l := l₁ ++ l₂) (by simp [h₁, h₂])
  have h1 : chainNorm U (g * h) - chainNorm U h ≤ chainNorm U g := by
    apply le_chainNorm
    intro l₁ h₁
    have : chainNorm U (g * h) - (l₁.map (escapeNorm U)).sum ≤ chainNorm U h :=
      le_chainNorm U h fun l₂ h₂ => by linarith [key l₁ l₂ h₁ h₂]
    linarith
  linarith

theorem chainNorm_inv_le {U : Set G} (hU : U⁻¹ = U) (g : G) :
    chainNorm U g⁻¹ ≤ chainNorm U g := by
  apply le_chainNorm
  intro l hl
  have hl' : ((l.map fun x => x⁻¹).reverse).prod = g⁻¹ := by rw [← List.prod_inv_reverse, hl]
  have := chainNorm_le_sum U hl'
  simpa [Function.comp_def, escapeNorm_inv hU] using this

theorem chainNorm_inv {U : Set G} (hU : U⁻¹ = U) (g : G) : chainNorm U g⁻¹ = chainNorm U g :=
  le_antisymm (chainNorm_inv_le hU g) (by simpa using chainNorm_inv_le hU g⁻¹)

theorem chainNorm_pow_le (U : Set G) (g : G) (n : ℕ) :
    chainNorm U (g ^ n) ≤ n * chainNorm U g := by
  induction n with
  | zero => simp [chainNorm_one]
  | succ n ih =>
    rw [pow_succ]
    calc chainNorm U (g ^ n * g) ≤ chainNorm U (g ^ n) + chainNorm U g := chainNorm_mul_le U _ _
      _ ≤ n * chainNorm U g + chainNorm U g := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * chainNorm U g := by push_cast; ring

theorem escapeNorm_le_mul_chainNorm {U : Set G} {K : ℝ} (hK : 0 < K)
    (h : ∀ l : List G, escapeNorm U l.prod ≤ K * (l.map (escapeNorm U)).sum) (g : G) :
    escapeNorm U g ≤ K * chainNorm U g := by
  rw [← div_le_iff₀' hK]
  apply le_chainNorm
  intro l hl
  subst hl
  rw [div_le_iff₀' hK]
  exact h l

end ChainNorm

theorem exists_weakGleasonNorm (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] (h : NoSmallSubgroups G) :
    Nonempty (WeakGleasonNorm G) := by
  obtain ⟨W₀, hW₀, hcomp⟩ := exists_nhds_escapeNorm_comparable h
  obtain ⟨U₀, hU₀o, hU₀1, hU₀W, hU₀s, K, hK⟩ := exists_escapeNorm_list_prod_le h hW₀
  have hKpos : 0 < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hEN : ∀ g, escapeNorm U₀ g ≤ max K 1 * chainNorm U₀ g :=
    escapeNorm_le_mul_chainNorm hKpos fun l =>
      (hK l).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (chainNorm_sum_nonneg U₀ l))
  have hsmall : ∀ V ∈ 𝓝 (1 : G), ∃ r : ℝ, 0 < r ∧ ∀ x, chainNorm U₀ x < r → x ∈ V := by
    intro V hV
    obtain ⟨K₁, hK₁, hK₁'⟩ := hcomp U₀ hU₀W V hV
    refine ⟨(K₁ * max K 1)⁻¹, by positivity, fun x hx => ?_⟩
    apply mem_of_escapeNorm_lt_one
    calc escapeNorm V x ≤ K₁ * escapeNorm U₀ x := hK₁' x
      _ ≤ K₁ * (max K 1 * chainNorm U₀ x) := mul_le_mul_of_nonneg_left (hEN x) hK₁.le
      _ < K₁ * (max K 1 * (K₁ * max K 1)⁻¹) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hx hKpos) hK₁
      _ = 1 := by field_simp
  have hU₀n : U₀ ∈ 𝓝 (1 : G) := hU₀o.mem_nhds hU₀1
  obtain ⟨U₁, hU₁, hU₁d⟩ := exists_nhds_split_inv hU₀n
  obtain ⟨r₁, hr₁, hr₁'⟩ := hsmall U₁ hU₁
  obtain ⟨K₂, hK₂, hK₂'⟩ := hcomp U₀ hU₀W U₁ hU₁
  set C := max (max 1 (2 * K₂ * max K 1)) (2 / r₁) with hC
  have hC1 : 1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : 2 * K₂ * max K 1 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : 2 / r₁ ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hC1
  have hCr : C⁻¹ < r₁ := by
    rw [inv_lt_comm₀ hCpos hr₁]
    calc r₁⁻¹ < 2 / r₁ := by rw [div_eq_mul_inv]; linarith [inv_pos.2 hr₁]
      _ ≤ C := hC3
  have hU₁U₀ : ∀ x ∈ U₁, x ∈ U₀ := fun x hx => by simpa using hU₁d x hx 1 (mem_of_mem_nhds hU₁)
  refine ⟨{
    nrm := chainNorm U₀
    C := C
    one_le_C := hC1
    nrm_nonneg := chainNorm_nonneg U₀
    nrm_one := chainNorm_one U₀
    nrm_inv := chainNorm_inv hU₀s
    nrm_mul_le := chainNorm_mul_le U₀
    hasBasis := ?_
    escape := ?_ }⟩
  · refine ⟨fun t => ⟨fun ht => ?_, ?_⟩⟩
    · obtain ⟨r, hr, hr'⟩ := hsmall t ht
      exact ⟨r, hr, fun x hx => hr' x hx⟩
    · rintro ⟨r, hr, hsub⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
      obtain ⟨V, hV, hV'⟩ := exists_nhds_escapeNorm_le hU₀n m
      apply mem_of_superset hV
      intro x hx
      apply hsub
      show chainNorm U₀ x < r
      calc chainNorm U₀ x ≤ escapeNorm U₀ x := chainNorm_le_escapeNorm U₀ x
        _ ≤ ((m : ℝ) + 1)⁻¹ := hV' x hx
        _ < r := by rwa [one_div] at hm
  · intro g n hn
    have hnn : 0 ≤ C * chainNorm U₀ (g ^ n) := mul_nonneg hCpos.le (chainNorm_nonneg U₀ _)
    rcases (chainNorm_nonneg U₀ g).lt_or_eq with hg | hg
    swap
    · rw [← hg, mul_zero]
      exact hnn
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [Nat.cast_zero, zero_mul]
      exact hnn
    have he0 : 0 < escapeNorm U₀ g := lt_of_lt_of_le hg (chainNorm_le_escapeNorm U₀ g)
    have hex := exists_pow_notMem_of_escapeNorm_pos he0
    classical
    obtain ⟨hm1, hmU⟩ := Nat.find_spec hex
    have hlt : ∀ k, 1 ≤ k → k < Nat.find hex → g ^ k ∈ U₀ := by
      intro k hk1 hkm
      by_contra hc
      exact Nat.find_min hex hkm ⟨hk1, hc⟩
    generalize Nat.find hex = m at hm1 hmU hlt
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hem : escapeNorm U₀ g ≤ (m : ℝ)⁻¹ := by
      have := escapeNorm_le (U := U₀) (g := g) (n := m - 1)
        (fun k hk1 hk2 => hlt k hk1 (by omega))
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        rw [Nat.cast_sub hm1]
        ring
      rwa [hcast] at this
    have hi : ∀ i, 1 ≤ i → i ≤ n → g ^ i ∈ U₁ := by
      intro i _ hin
      apply hr₁'
      calc chainNorm U₀ (g ^ i) ≤ i * chainNorm U₀ g := chainNorm_pow_le U₀ g i
        _ ≤ n * chainNorm U₀ g :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hin) (chainNorm_nonneg U₀ g)
        _ ≤ C⁻¹ := hn
        _ < r₁ := hCr
    have hnm : n < m := by
      by_contra hc
      push Not at hc
      exact hmU (hU₁U₀ _ (hi m hm1 hc))
    have hq1 : 1 ≤ m / n + 1 := Nat.le_add_left 1 (m / n)
    have hqn : m < n * (m / n + 1) := Nat.lt_mul_div_succ m hn1
    have hqn'' : n * (m / n + 1) ≤ m + n := by
      have := Nat.mul_div_le m n
      rw [Nat.mul_add_one]
      omega
    have hqn' : n * (m / n + 1) ≤ 2 * m := by omega
    generalize m / n + 1 = q at hq1 hqn hqn' hqn''
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hnot : (g ^ n) ^ q ∉ U₁ := by
      intro hmem
      rw [← pow_mul] at hmem
      have hi1 : 1 ≤ n * q - m := by omega
      have hi2 : n * q - m ≤ n := by omega
      have hdiv : g ^ (n * q) / g ^ (n * q - m) = g ^ m := by
        rw [div_eq_iff_eq_mul, ← pow_add]
        congr 1
        omega
      have := hU₁d _ hmem _ (hi _ hi1 hi2)
      rw [hdiv] at this
      exact hmU this
    have hq : (q : ℝ)⁻¹ ≤ escapeNorm U₁ (g ^ n) := le_escapeNorm hq1 hnot
    have hnq : (n : ℝ) * (m : ℝ)⁻¹ ≤ 2 * (q : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hmpos hqpos]
      exact_mod_cast hqn'
    have hnpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (n : ℝ) * chainNorm U₀ g ≤ n * escapeNorm U₀ g :=
          mul_le_mul_of_nonneg_left (chainNorm_le_escapeNorm U₀ g) hnpos
      _ ≤ n * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hem hnpos
      _ ≤ 2 * (q : ℝ)⁻¹ := hnq
      _ ≤ 2 * escapeNorm U₁ (g ^ n) := by linarith
      _ ≤ 2 * (K₂ * escapeNorm U₀ (g ^ n)) := by linarith [hK₂' (g ^ n)]
      _ ≤ 2 * (K₂ * (max K 1 * chainNorm U₀ (g ^ n))) := by
          have := mul_le_mul_of_nonneg_left (hEN (g ^ n)) hK₂.le
          linarith
      _ = (2 * K₂ * max K 1) * chainNorm U₀ (g ^ n) := by ring
      _ ≤ C * chainNorm U₀ (g ^ n) :=
          mul_le_mul_of_nonneg_right hC2 (chainNorm_nonneg U₀ _)

end Bost.LieQuotient.Gleason
