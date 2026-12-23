module

public import Bost.LieQuotient.Gleason.OneParam
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason

namespace WeakGleasonNorm

variable {G : Type*} [Group G] [TopologicalSpace G] (N : WeakGleasonNorm G)

theorem abs_nrm_sub_le (g h : G) : |N.nrm g - N.nrm h| ≤ N.nrm (h⁻¹ * g) := by
  have h2 : N.nrm (g⁻¹ * h) = N.nrm (h⁻¹ * g) := by rw [← N.nrm_inv, mul_inv_rev, inv_inv]
  rw [abs_le]
  constructor
  · have := N.nrm_mul_le g (g⁻¹ * h)
    rw [mul_inv_cancel_left] at this
    linarith
  · have := N.nrm_mul_le h (h⁻¹ * g)
    rw [mul_inv_cancel_left] at this
    linarith

theorem continuous_nrm [IsTopologicalGroup G] : Continuous N.nrm := by
  rw [continuous_iff_continuousAt]
  intro h
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : Tendsto (fun g => h⁻¹ * g) (𝓝 h) (𝓝 1) := by
    have := (continuous_const_mul h⁻¹).tendsto h
    rwa [inv_mul_cancel] at this
  filter_upwards [h1 (N.hasBasis.mem_of_mem hε)] with g hg
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (N.abs_nrm_sub_le g h) hg

theorem nrm_eq_zero_iff [IsTopologicalGroup G] [T2Space G] {g : G} : N.nrm g = 0 ↔ g = 1 := by
  constructor
  · intro hg
    by_contra hne
    have hmem : ({g}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
      isOpen_compl_singleton.mem_nhds (by simpa [eq_comm] using hne)
    obtain ⟨r, hr, hsub⟩ := N.hasBasis.mem_iff.mp hmem
    have : g ∈ ({g}ᶜ : Set G) := hsub (by simp [hg, hr])
    simp at this
  · rintro rfl
    exact N.nrm_one

theorem exists_isCompact [IsTopologicalGroup G] [LocallyCompactSpace G] :
    ∃ r > 0, IsCompact {g : G | N.nrm g ≤ r} := by
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨r, hr, hsub⟩ := N.hasBasis.mem_iff.mp hKn
  refine ⟨r / 2, by positivity,
    hK.of_isClosed_subset (isClosed_le N.continuous_nrm continuous_const) ?_⟩
  intro g hg
  simp only [Set.mem_ofPred_eq] at hg
  exact hsub (show N.nrm g < r by linarith)

theorem nrm_le_supN [IsTopologicalGroup G] (X : OneParam G) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    N.nrm (X t) ≤ N.supN X :=
  le_csSup (isCompact_Icc.image (N.continuous_nrm.comp X.continuous)).bddAbove ⟨t, ht, rfl⟩

theorem supN_nonneg [IsTopologicalGroup G] (X : OneParam G) : 0 ≤ N.supN X :=
  le_trans (N.nrm_nonneg (X 0)) (N.nrm_le_supN X ⟨by norm_num, by norm_num⟩)

omit [TopologicalSpace G] in
theorem map_natCast_mul_of_map_add {γ : ℝ → G} (hγ : ∀ s t, γ (s + t) = γ s * γ t) (n : ℕ)
    (s : ℝ) : γ (n * s) = γ s ^ n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    have h0 := hγ 0 0
    rw [add_zero] at h0
    exact mul_eq_left.mp h0.symm
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hγ, ih, pow_succ]

theorem nrm_le_of_map_add {γ : ℝ → G} (hγ : ∀ s t, γ (s + t) = γ s * γ t) {T ε : ℝ} (hT : 0 < T)
    (hε : ε ≤ 1 / (2 * N.C ^ 2)) (h : ∀ t, |t| ≤ T → N.nrm (γ t) ≤ ε) {t : ℝ} (ht : |t| ≤ T) :
    N.nrm (γ t) ≤ 2 * N.C * ε * |t| / T := by
  have hC := N.C_pos
  have hpow := map_natCast_mul_of_map_add hγ
  rcases eq_or_ne t 0 with rfl | ht0
  · have h0 := hpow 0 0
    simp only [Nat.cast_zero, zero_mul, pow_zero] at h0
    rw [h0, N.nrm_one]
    simp
  · have hta : 0 < |t| := abs_pos.mpr ht0
    have hn1 : 1 ≤ ⌊T / |t|⌋₊ := by
      rw [Nat.one_le_floor_iff, le_div_iff₀ hta]
      linarith
    have hk : ∀ k ≤ ⌊T / |t|⌋₊, N.nrm (γ t ^ k) ≤ ε := by
      intro k hk
      rw [← hpow]
      apply h
      rw [abs_mul, Nat.abs_cast]
      calc (k : ℝ) * |t| ≤ (⌊T / |t|⌋₊ : ℝ) * |t| := by
            gcongr
        _ ≤ T / |t| * |t| := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = T := by field_simp
    have hb := N.escape_bound hε hk
    have hfl := Nat.lt_floor_add_one (T / |t|)
    have hn1' : (1 : ℝ) ≤ ⌊T / |t|⌋₊ := by exact_mod_cast hn1
    have hTn : T ≤ 2 * |t| * ⌊T / |t|⌋₊ := by
      have h2 : T / |t| < 2 * ⌊T / |t|⌋₊ := by linarith
      rw [div_lt_iff₀ hta] at h2
      linarith
    rw [le_div_iff₀ hT]
    nlinarith [mul_nonneg (N.nrm_nonneg (γ t)) (sub_nonneg.mpr hTn),
      mul_nonneg (abs_nonneg t) (sub_nonneg.mpr hb)]

theorem nrm_le_mul_nrm_one [IsTopologicalGroup G] {γ : ℝ → G} (hγc : Continuous γ)
    (hγ : ∀ s t, γ (s + t) = γ s * γ t) {ε : ℝ} (hε : ε ≤ 1 / (4 * N.C ^ 2))
    (h : ∀ t, |t| ≤ 1 → N.nrm (γ t) ≤ ε) {t : ℝ} (ht : |t| ≤ 1) :
    N.nrm (γ t) ≤ N.C * |t| * N.nrm (γ 1) := by
  have hC := N.C_pos
  have hC1 := N.one_le_C
  have hpow := map_natCast_mul_of_map_add hγ
  have hε2 : ε ≤ 1 / (2 * N.C ^ 2) := le_trans hε (by gcongr; norm_num)
  have hε0 : 0 ≤ ε := le_trans (N.nrm_nonneg _) (h 0 (by simp))
  have hγ0 : γ 0 = 1 := by
    have h0 := hpow 0 0
    simpa using h0
  have hγneg : ∀ s, γ (-s) = (γ s)⁻¹ := by
    intro s
    rw [eq_inv_iff_mul_eq_one, ← hγ, neg_add_cancel, hγ0]
  have hstep : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * N.nrm (γ (1 / m)) ≤ N.C * N.nrm (γ 1) := by
    intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hL := N.nrm_le_of_map_add hγ one_pos hε2 h (t := 1 / m)
      (by rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ (by exact_mod_cast hm) hm'.le)
    rw [abs_of_pos (by positivity), div_one] at hL
    have hsmall : (m : ℝ) * N.nrm (γ (1 / m)) ≤ N.C⁻¹ := by
      have e1 : (m : ℝ) * N.nrm (γ (1 / m)) ≤ 2 * N.C * ε := by
        calc (m : ℝ) * N.nrm (γ (1 / m)) ≤ m * (2 * N.C * ε * (1 / m)) := by gcongr
          _ = 2 * N.C * ε := by field_simp
      have e2 : 2 * N.C * ε ≤ N.C⁻¹ := by
        rw [le_div_iff₀ (by positivity)] at hε
        rw [← one_div, le_div_iff₀ hC]
        nlinarith
      linarith
    have he := N.escape (γ (1 / m)) m hsmall
    rwa [← hpow, mul_one_div_cancel hm'.ne'] at he
  have hrat : ∀ m j : ℕ, 1 ≤ m → j ≤ m → N.nrm (γ (j / m)) ≤ N.C * (j / m) * N.nrm (γ 1) := by
    intro m j hm hj
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have e : (j : ℝ) / m = j * (1 / m) := by ring
    rw [show γ ((j : ℝ) / m) = γ (1 / m) ^ j by rw [e, hpow]]
    calc N.nrm (γ (1 / m) ^ j) ≤ j * N.nrm (γ (1 / m)) := N.nrm_pow_le _ _
      _ = (j / m) * (m * N.nrm (γ (1 / m))) := by field_simp
      _ ≤ (j / m) * (N.C * N.nrm (γ 1)) :=
          mul_le_mul_of_nonneg_left (hstep m hm) (by positivity)
      _ = N.C * (j / m) * N.nrm (γ 1) := by ring
  have hpos : ∀ s, 0 ≤ s → s ≤ 1 → N.nrm (γ s) ≤ N.C * s * N.nrm (γ 1) := by
    intro s hs0 hs1
    have hlim : Tendsto (fun m : ℕ => (⌊s * m⌋₊ : ℝ) / m) atTop (𝓝 s) :=
      (tendsto_nat_floor_mul_div_atTop hs0).comp tendsto_natCast_atTop_atTop
    have hcont : Tendsto (fun m : ℕ => N.nrm (γ ((⌊s * m⌋₊ : ℝ) / m)) - N.C * ((⌊s * m⌋₊ : ℝ) / m) * N.nrm (γ 1))
        atTop (𝓝 (N.nrm (γ s) - N.C * s * N.nrm (γ 1))) := by
      apply Tendsto.sub
      · exact ((N.continuous_nrm.comp hγc).tendsto s).comp hlim
      · exact ((tendsto_const_nhds.mul hlim).mul tendsto_const_nhds)
    have hle : ∀ᶠ m : ℕ in atTop,
        N.nrm (γ ((⌊s * m⌋₊ : ℝ) / m)) - N.C * ((⌊s * m⌋₊ : ℝ) / m) * N.nrm (γ 1) ≤ 0 := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hj : ⌊s * m⌋₊ ≤ m := by
        apply Nat.floor_le_of_le
        calc s * m ≤ 1 * m := by gcongr
          _ = m := one_mul _
      linarith [hrat m _ hm hj]
    have := le_of_tendsto hcont hle
    linarith
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0]
    exact hpos t ht0 (le_trans (le_abs_self t) ht)
  · rw [abs_of_nonpos ht0]
    have := hpos (-t) (by linarith) (by rw [abs_of_nonpos ht0] at ht; exact ht)
    rwa [hγneg, N.nrm_inv] at this

end WeakGleasonNorm

namespace GleasonNorm

variable {G : Type*} [Group G] [TopologicalSpace G] (N : GleasonNorm G)

theorem nrm_conj_le {g h : G} (hg : N.nrm g ≤ N.C⁻¹) (hh : N.nrm h ≤ N.C⁻¹) :
    N.nrm (g * h * g⁻¹) ≤ 2 * N.nrm h := by
  have hC := N.C_pos
  have hc := N.comm h g⁻¹ hh (by rwa [N.nrm_inv])
  rw [inv_inv, N.nrm_inv] at hc
  have e : g * h * g⁻¹ = h * (h⁻¹ * g * h * g⁻¹) := by group
  have hCg : N.C * N.nrm g ≤ 1 := by
    calc N.C * N.nrm g ≤ N.C * N.C⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hC.ne'
  rw [e]
  calc N.nrm (h * (h⁻¹ * g * h * g⁻¹)) ≤ N.nrm h + N.nrm (h⁻¹ * g * h * g⁻¹) := N.nrm_mul_le _ _
    _ ≤ 2 * N.nrm h := by nlinarith [N.nrm_nonneg h]

theorem d_step {m n : ℕ} {g h : G} (hmn : m + 1 ≤ n) (hg : n * N.nrm g ≤ N.C⁻¹)
    (hh : n * N.nrm h ≤ N.C⁻¹) :
    N.d (g ^ (m + 1) * h ^ (m + 1)) (g * h * (g ^ m * h ^ m)) ≤
      2 * N.C * n * N.nrm g * N.nrm h := by
  have hC := N.C_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_add_left 1 m) hmn)
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_succ m) hmn)
  have hgn := N.nrm_nonneg g
  have hhn := N.nrm_nonneg h
  have hh1 : N.nrm h ≤ N.C⁻¹ := le_trans (by nlinarith) hh
  have hgm : N.nrm (g ^ m) ≤ N.C⁻¹ :=
    le_trans (N.nrm_pow_le g m) (le_trans (by nlinarith) hg)
  have hhm : N.nrm ((h ^ m)⁻¹) ≤ N.C⁻¹ := by
    rw [N.nrm_inv]
    exact le_trans (N.nrm_pow_le h m) (le_trans (by nlinarith) hh)
  have hc := N.comm h (g ^ m) hh1 hgm
  have hgm0 := N.nrm_nonneg (g ^ m)
  have hc1 : N.nrm (h⁻¹ * (g ^ m)⁻¹ * h * g ^ m) ≤ N.C⁻¹ := by
    have hCinv : N.C * N.C⁻¹ = 1 := mul_inv_cancel₀ hC.ne'
    have hpos : 0 ≤ N.C⁻¹ := inv_nonneg.mpr hC.le
    calc N.nrm (h⁻¹ * (g ^ m)⁻¹ * h * g ^ m) ≤ N.C * N.nrm h * N.nrm (g ^ m) := hc
      _ ≤ N.C * N.C⁻¹ * N.C⁻¹ := by gcongr
      _ = N.C⁻¹ := by rw [hCinv, one_mul]
  have hconj := N.nrm_conj_le hhm hc1
  have e : (g ^ (m + 1) * h ^ (m + 1))⁻¹ * (g * h * (g ^ m * h ^ m)) =
      (h ^ m)⁻¹ * (h⁻¹ * (g ^ m)⁻¹ * h * g ^ m) * ((h ^ m)⁻¹)⁻¹ := by group
  unfold WeakGleasonNorm.d
  rw [e]
  have hgmn : N.nrm (g ^ m) ≤ n * N.nrm g :=
    le_trans (N.nrm_pow_le g m) (by nlinarith)
  calc _ ≤ 2 * N.nrm (h⁻¹ * (g ^ m)⁻¹ * h * g ^ m) := hconj
    _ ≤ 2 * (N.C * N.nrm h * N.nrm (g ^ m)) := by gcongr
    _ ≤ 2 * (N.C * N.nrm h * (n * N.nrm g)) := by gcongr
    _ = 2 * N.C * n * N.nrm g * N.nrm h := by ring

theorem d_pow_mul_pow_le {n : ℕ} {g h : G} (hg : n * N.nrm g ≤ N.C⁻¹) (hh : n * N.nrm h ≤ N.C⁻¹) :
    N.d (g ^ n * h ^ n) ((g * h) ^ n) ≤ 2 * N.C * n ^ 2 * N.nrm g * N.nrm h := by
  have hC := N.C_pos
  have key : ∀ m ≤ n, ∀ k : ℕ, N.d ((g * h) ^ k * (g ^ m * h ^ m)) ((g * h) ^ (k + m)) ≤
      2 * N.C * n * m * N.nrm g * N.nrm h := by
    intro m
    induction m with
    | zero =>
      intro _ k
      simp [N.d_self]
    | succ m ih =>
      intro hm k
      have h1 := ih (by omega) (k + 1)
      have h2 := N.d_step hm hg hh
      have e1 : (g * h) ^ (k + 1) * (g ^ m * h ^ m) = (g * h) ^ k * (g * h * (g ^ m * h ^ m)) := by
        rw [pow_succ, mul_assoc]
      have e2 : k + 1 + m = k + (m + 1) := by omega
      rw [e1, e2] at h1
      have h3 := N.d_triangle ((g * h) ^ k * (g ^ (m + 1) * h ^ (m + 1)))
        ((g * h) ^ k * (g * h * (g ^ m * h ^ m))) ((g * h) ^ (k + (m + 1)))
      rw [N.d_mul_left] at h3
      push_cast
      nlinarith
  have := key n le_rfl 0
  simp only [pow_zero, one_mul, zero_add] at this
  calc _ ≤ 2 * N.C * n * n * N.nrm g * N.nrm h := this
    _ = _ := by ring

theorem pow_bounds {n : ℕ} {g h : G} (hg : n * N.nrm g ≤ 1 / (4 * N.C ^ 2))
    (hh : n * N.nrm h ≤ 1 / (4 * N.C ^ 2)) :
    n * N.d g h ≤ 2 * N.C * N.d (g ^ n) (h ^ n) ∧ N.d (g ^ n) (h ^ n) ≤ 2 * N.C * n * N.d g h := by
  have hC := N.C_pos
  have hC1 := N.one_le_C
  set k := h⁻¹ * g with hk
  have hgk : g = h * k := by rw [hk, mul_inv_cancel_left]
  have hdk : N.d g h = N.nrm k := by
    unfold WeakGleasonNorm.d
    rw [hk, ← N.nrm_inv, mul_inv_rev, inv_inv]
  have hkle : N.nrm k ≤ N.nrm h + N.nrm g := by
    rw [hk]
    calc N.nrm (h⁻¹ * g) ≤ N.nrm h⁻¹ + N.nrm g := N.nrm_mul_le _ _
      _ = N.nrm h + N.nrm g := by rw [N.nrm_inv]
  have hq : 1 / (4 * N.C ^ 2) ≤ N.C⁻¹ / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), ← one_div]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hC]
    nlinarith
  have hCi : 0 ≤ N.C⁻¹ := inv_nonneg.mpr hC.le
  have hkn' : (n : ℝ) * N.nrm k ≤ n * N.nrm h + n * N.nrm g := by
    have := mul_le_mul_of_nonneg_left hkle (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hkn : n * N.nrm k ≤ N.C⁻¹ := by linarith
  have hhn : n * N.nrm h ≤ N.C⁻¹ := by linarith
  have hA := N.d_pow_mul_pow_le hhn hkn
  have hesc := N.escape k n hkn
  have hkpow : N.nrm (k ^ n) ≤ n * N.nrm k := N.nrm_pow_le k n
  have hdhk : N.d (h ^ n * k ^ n) (h ^ n) = N.nrm (k ^ n) := by
    unfold WeakGleasonNorm.d
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, N.nrm_inv]
  have t1 := N.d_triangle (g ^ n) (h ^ n * k ^ n) (h ^ n)
  have t2 := N.d_triangle (h ^ n * k ^ n) (g ^ n) (h ^ n)
  have hAg : N.d (h ^ n * k ^ n) (g ^ n) ≤ 2 * N.C * n ^ 2 * N.nrm h * N.nrm k := by
    rw [hgk]; exact hA
  have hAg' : N.d (g ^ n) (h ^ n * k ^ n) ≤ 2 * N.C * n ^ 2 * N.nrm h * N.nrm k := by
    rw [N.d_comm]; exact hAg
  have hnh : 2 * N.C * n * N.nrm h ≤ 1 / (2 * N.C) := by
    have : 2 * N.C * (n * N.nrm h) ≤ 2 * N.C * (1 / (4 * N.C ^ 2)) := by gcongr
    calc 2 * N.C * n * N.nrm h = 2 * N.C * (n * N.nrm h) := by ring
      _ ≤ 2 * N.C * (1 / (4 * N.C ^ 2)) := this
      _ = 1 / (2 * N.C) := by field_simp; ring
  have hsq : 2 * N.C * n ^ 2 * N.nrm h * N.nrm k = (2 * N.C * n * N.nrm h) * (n * N.nrm k) := by ring
  have hnk0 : 0 ≤ n * N.nrm k := mul_nonneg (Nat.cast_nonneg n) (N.nrm_nonneg k)
  have hiC : 1 / (2 * N.C) ≤ N.C⁻¹ / 2 := by
    rw [← one_div, div_div, mul_comm]
  have hiC' : N.C⁻¹ / 2 + 1 ≤ 2 * N.C := by
    have : N.C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC1
    linarith
  rw [hdk]
  constructor
  · have e1 : n * N.nrm k ≤ N.C * N.nrm (k ^ n) := hesc
    rw [← hdhk] at e1
    have hmul : (2 * N.C * n * N.nrm h) * (n * N.nrm k) ≤ 1 / (2 * N.C) * (n * N.nrm k) :=
      mul_le_mul_of_nonneg_right hnh hnk0
    have hcalc : 1 / (2 * N.C) * (n * N.nrm k) * N.C = (n * N.nrm k) / 2 := by
      field_simp
    nlinarith
  · have hmul : (2 * N.C * n * N.nrm h) * (n * N.nrm k) ≤ (N.C⁻¹ / 2) * (n * N.nrm k) :=
      mul_le_mul_of_nonneg_right (le_trans hnh hiC) hnk0
    have : (N.C⁻¹ / 2) * (n * N.nrm k) + n * N.nrm k ≤ 2 * N.C * (n * N.nrm k) := by
      nlinarith
    nlinarith

theorem le_d_pow {n : ℕ} {g h : G} (hg : n * N.nrm g ≤ 1 / (4 * N.C ^ 2))
    (hh : n * N.nrm h ≤ 1 / (4 * N.C ^ 2)) :
    n * N.d g h ≤ 2 * N.C * N.d (g ^ n) (h ^ n) :=
  (N.pow_bounds hg hh).1

theorem d_pow_le {n : ℕ} {g h : G} (hg : n * N.nrm g ≤ 1 / (4 * N.C ^ 2))
    (hh : n * N.nrm h ≤ 1 / (4 * N.C ^ 2)) :
    N.d (g ^ n) (h ^ n) ≤ 2 * N.C * n * N.d g h :=
  (N.pow_bounds hg hh).2

end GleasonNorm

end Bost.LieQuotient.Gleason
