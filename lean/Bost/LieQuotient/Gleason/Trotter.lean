module

public import Bost.LieQuotient.Gleason.Dilation

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason

namespace OneParam

variable {G : Type*} [Group G] [TopologicalSpace G]

private theorem eventually_abs_le {T : ℝ} (hT : 0 < T) : ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ T := by
  filter_upwards [Icc_mem_nhds (by linarith : -T < 0) hT] with t ht using abs_le.2 ht

private noncomputable def tr (X Y : OneParam G) (t : ℝ) (n : ℕ) : G := (X (t / n) * Y (t / n)) ^ n

private theorem nrm_div_le (N : WeakGleasonNorm G) {V : OneParam G} {c T : ℝ}
    (hV : ∀ s, |s| ≤ T → N.nrm (V s) ≤ c * |s|) {t : ℝ} (ht : |t| ≤ T) {n : ℕ} (hn : 1 ≤ n) :
    n * N.nrm (V (t / n)) ≤ c * |t| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : |t / n| = |t| / n := by rw [abs_div, Nat.abs_cast]
  have h2 : |t / n| ≤ T := by
    rw [h1]
    exact le_trans (div_le_self (abs_nonneg t) (by exact_mod_cast hn)) ht
  calc (n : ℝ) * N.nrm (V (t / n)) ≤ n * (c * |t / n|) :=
        mul_le_mul_of_nonneg_left (hV _ h2) hn'.le
    _ = c * |t| := by
      rw [h1]
      field_simp

private theorem d_le_nrm_add (N : WeakGleasonNorm G) (u v : G) : N.d u v ≤ N.nrm u + N.nrm v := by
  unfold WeakGleasonNorm.d
  calc N.nrm (u⁻¹ * v) ≤ N.nrm u⁻¹ + N.nrm v := N.nrm_mul_le _ _
    _ = N.nrm u + N.nrm v := by rw [N.nrm_inv]

private theorem d_mul_right_le (N : GleasonNorm G) {u v w : G} (hw : N.nrm w ≤ N.C⁻¹)
    (huv : N.d u v ≤ N.C⁻¹) : N.d (u * w) (v * w) ≤ 2 * N.d u v := by
  unfold WeakGleasonNorm.d at huv ⊢
  have e : (u * w)⁻¹ * (v * w) = w⁻¹ * (u⁻¹ * v) * w⁻¹⁻¹ := by group
  rw [e]
  exact N.nrm_conj_le (by rwa [N.nrm_inv]) huv

private theorem d_tr_mul_le (N : GleasonNorm G) {X Y : OneParam G} {T α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hs : (α + β) * T ≤ 1 / (4 * N.C ^ 2))
    (hX : ∀ s, |s| ≤ T → N.nrm (X s) ≤ α * |s|) (hY : ∀ s, |s| ≤ T → N.nrm (Y s) ≤ β * |s|)
    {t : ℝ} (ht : |t| ≤ T) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    N.d (tr X Y t n) (tr X Y t (n * m)) ≤ 4 * N.C ^ 2 * α * β * t ^ 2 / n := by
  have hC := N.C_pos
  have hC1 := N.one_le_C
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnm : 1 ≤ n * m := Nat.mul_pos hn hm
  have hx := nrm_div_le N.toWeakGleasonNorm hX ht hnm
  have hy := nrm_div_le N.toWeakGleasonNorm hY ht hnm
  have heq : ∀ V : OneParam G, V (t / n) = V (t / (n * m : ℕ)) ^ m := by
    intro V
    rw [← V.map_natCast_mul]
    congr 1
    push_cast
    field_simp
  have h1 : tr X Y t n = (X (t / (n * m : ℕ)) ^ m * Y (t / (n * m : ℕ)) ^ m) ^ n := by
    rw [tr, heq X, heq Y]
  have h2 : tr X Y t (n * m) = ((X (t / (n * m : ℕ)) * Y (t / (n * m : ℕ))) ^ m) ^ n := by
    rw [tr, ← pow_mul, Nat.mul_comm m n]
  rw [h1, h2]
  generalize X (t / (n * m : ℕ)) = x at hx ⊢
  generalize Y (t / (n * m : ℕ)) = y at hy ⊢
  push_cast at hx hy
  have hx0 := N.nrm_nonneg x
  have hy0 := N.nrm_nonneg y
  have hT : 0 ≤ T := le_trans (abs_nonneg t) ht
  have hρ : 1 / (4 * N.C ^ 2) ≤ N.C⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hC (by nlinarith)
  have hαt : α * |t| ≤ α * T := mul_le_mul_of_nonneg_left ht hα
  have hβt : β * |t| ≤ β * T := mul_le_mul_of_nonneg_left ht hβ
  have hsum : α * |t| + β * |t| ≤ 1 / (4 * N.C ^ 2) := by nlinarith
  have hα0 : 0 ≤ α * |t| := mul_nonneg hα (abs_nonneg t)
  have hβ0 : 0 ≤ β * |t| := mul_nonneg hβ (abs_nonneg t)
  have hmx' : (m : ℝ) * N.nrm x ≤ n * m * N.nrm x := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hm'.le hx0) hn1
  have hmy' : (m : ℝ) * N.nrm y ≤ n * m * N.nrm y := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hm'.le hy0) hn1
  have hmx : (m : ℝ) * N.nrm x ≤ N.C⁻¹ := by linarith
  have hmy : (m : ℝ) * N.nrm y ≤ N.C⁻¹ := by linarith
  have hD1 := N.d_pow_mul_pow_le hmx hmy
  have hpx := N.nrm_pow_le x m
  have hpy := N.nrm_pow_le y m
  have hgn : (n : ℝ) * N.nrm (x ^ m * y ^ m) ≤ 1 / (4 * N.C ^ 2) := by
    have h4 := N.nrm_mul_le (x ^ m) (y ^ m)
    have h5 : N.nrm (x ^ m * y ^ m) ≤ m * N.nrm x + m * N.nrm y := by linarith
    have := mul_le_mul_of_nonneg_left h5 hn'.le
    linarith
  have hhn : (n : ℝ) * N.nrm ((x * y) ^ m) ≤ 1 / (4 * N.C ^ 2) := by
    have h3 := N.nrm_pow_le (x * y) m
    have h4 := mul_le_mul_of_nonneg_left (N.nrm_mul_le x y) hm'.le
    have h5 : N.nrm ((x * y) ^ m) ≤ m * N.nrm x + m * N.nrm y := by linarith
    have := mul_le_mul_of_nonneg_left h5 hn'.le
    linarith
  have hD2 := N.d_pow_le hgn hhn
  rw [le_div_iff₀ hn']
  have hD1' : N.d (x ^ m * y ^ m) ((x * y) ^ m) * (n ^ 2) ≤
      2 * N.C * ((n * m * N.nrm x) * (n * m * N.nrm y)) := by
    have := mul_le_mul_of_nonneg_right hD1 (sq_nonneg (n : ℝ))
    linarith
  have hprod : (n * m * N.nrm x) * (n * m * N.nrm y) ≤ (α * |t|) * (β * |t|) :=
    mul_le_mul hx hy (by positivity) hα0
  have ht2 : (α * |t|) * (β * |t|) = α * β * t ^ 2 := by
    rw [← sq_abs t]
    ring
  calc N.d ((x ^ m * y ^ m) ^ n) (((x * y) ^ m) ^ n) * n
      ≤ (2 * N.C * n * N.d (x ^ m * y ^ m) ((x * y) ^ m)) * n :=
        mul_le_mul_of_nonneg_right hD2 hn'.le
    _ = 2 * N.C * (N.d (x ^ m * y ^ m) ((x * y) ^ m) * n ^ 2) := by ring
    _ ≤ 2 * N.C * (2 * N.C * ((n * m * N.nrm x) * (n * m * N.nrm y))) :=
        mul_le_mul_of_nonneg_left hD1' (by positivity)
    _ ≤ 2 * N.C * (2 * N.C * ((α * |t|) * (β * |t|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by positivity)) (by positivity)
    _ = 4 * N.C ^ 2 * α * β * t ^ 2 := by
        rw [ht2]
        ring

private theorem d_tr_le (N : GleasonNorm G) {X Y : OneParam G} {T α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hs : (α + β) * T ≤ 1 / (4 * N.C ^ 2))
    (hX : ∀ s, |s| ≤ T → N.nrm (X s) ≤ α * |s|) (hY : ∀ s, |s| ≤ T → N.nrm (Y s) ≤ β * |s|)
    {t : ℝ} (ht : |t| ≤ T) (n n' : ℕ) (hn : 1 ≤ n) (hn' : 1 ≤ n') :
    N.d (tr X Y t n) (tr X Y t n') ≤
      4 * N.C ^ 2 * α * β * t ^ 2 / n + 4 * N.C ^ 2 * α * β * t ^ 2 / n' := by
  calc N.d (tr X Y t n) (tr X Y t n')
      ≤ N.d (tr X Y t n) (tr X Y t (n * n')) + N.d (tr X Y t (n * n')) (tr X Y t n') :=
        N.d_triangle _ _ _
    _ ≤ _ := by
      refine add_le_add (d_tr_mul_le N hα hβ hs hX hY ht hn hn') ?_
      rw [N.d_comm, Nat.mul_comm]
      exact d_tr_mul_le N hα hβ hs hX hY ht hn' hn


private theorem exists_lip (N : GleasonNorm G) (X : OneParam G) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / (2 * N.C ^ 2)) :
    ∃ T > 0, ∃ α ≥ 0, α * T = 2 * N.C * ε ∧ ∀ s, |s| ≤ T → N.nrm (X s) ≤ α * |s| := by
  have hC := N.C_pos
  have h1 : {g | N.nrm g < ε} ∈ 𝓝 (1 : G) := N.hasBasis.mem_of_mem hε
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), N.nrm (X s) < ε := by
    have := X.continuous.tendsto 0
    rw [X.map_zero] at this
    exact this h1
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 h2
  have hT : (0 : ℝ) < δ / 2 := half_pos hδ
  refine ⟨δ / 2, hT, 2 * N.C * ε / (δ / 2), by positivity, by field_simp, fun s hs => ?_⟩
  have := N.nrm_le_of_map_add X.map_add hT hε'
    (fun u hu => (@hδ' u (by rw [Real.dist_eq, sub_zero]; linarith)).le) hs
  calc N.nrm (X s) ≤ 2 * N.C * ε * |s| / (δ / 2) := this
    _ = 2 * N.C * ε / (δ / 2) * |s| := by ring

private theorem exists_params (N : GleasonNorm G) (X Y Z : OneParam G) :
    ∃ T > 0, ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ (α + β + γ) * T ≤ 1 / (4 * N.C ^ 2) ∧
      (∀ s, |s| ≤ T → N.nrm (X s) ≤ α * |s|) ∧ (∀ s, |s| ≤ T → N.nrm (Y s) ≤ β * |s|) ∧
      (∀ s, |s| ≤ T → N.nrm (Z s) ≤ γ * |s|) := by
  have hC := N.C_pos
  have hC1 := N.one_le_C
  set ε := 1 / (24 * N.C ^ 3) with hεdef
  have hε : 0 < ε := by positivity
  have hε' : ε ≤ 1 / (2 * N.C ^ 2) := one_div_le_one_div_of_le (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hC1 (sq_nonneg N.C), pow_pos hC 3])
  obtain ⟨T₁, hT₁, α, hα, hα₁, hX⟩ := exists_lip N X hε hε'
  obtain ⟨T₂, hT₂, β, hβ, hβ₂, hY⟩ := exists_lip N Y hε hε'
  obtain ⟨T₃, hT₃, γ, hγ, hγ₃, hZ⟩ := exists_lip N Z hε hε'
  have h1 : min T₁ (min T₂ T₃) ≤ T₁ := min_le_left _ _
  have h2 : min T₁ (min T₂ T₃) ≤ T₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : min T₁ (min T₂ T₃) ≤ T₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨min T₁ (min T₂ T₃), lt_min hT₁ (lt_min hT₂ hT₃), α, β, γ, hα, hβ, hγ, ?_,
    fun s hs => hX s (hs.trans h1), fun s hs => hY s (hs.trans h2),
    fun s hs => hZ s (hs.trans h3)⟩
  have e : 6 * N.C * ε = 1 / (4 * N.C ^ 2) := by
    rw [hεdef]
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left h1 hα, mul_le_mul_of_nonneg_left h2 hβ,
    mul_le_mul_of_nonneg_left h3 hγ]

variable [IsTopologicalGroup G]

private theorem hasBasis_d (N : WeakGleasonNorm G) (x : G) :
    (𝓝 x).HasBasis (fun r : ℝ => 0 < r) (fun r => {g | N.d x g < r}) := by
  have h := N.hasBasis.map (x * ·)
  rw [map_mul_left_nhds_one] at h
  refine h.to_hasBasis (fun r hr => ⟨r, hr, ?_⟩) (fun r hr => ⟨r, hr, ?_⟩)
  · intro g hg
    exact ⟨x⁻¹ * g, hg, mul_inv_cancel_left x g⟩
  · rintro _ ⟨g, hg, rfl⟩
    simpa [WeakGleasonNorm.d] using hg

private theorem tendsto_iff_d (N : WeakGleasonNorm G) {ι : Type*} {l : Filter ι} {f : ι → G}
    {x : G} : Tendsto f l (𝓝 x) ↔ ∀ r : ℝ, 0 < r → ∀ᶠ i in l, N.d x (f i) < r :=
  (hasBasis_d N x).tendsto_right_iff

private theorem continuous_tr (X Y : OneParam G) (n : ℕ) : Continuous fun t => tr X Y t n := by
  unfold tr
  exact ((X.continuous.comp (continuous_id.div_const _)).mul
    (Y.continuous.comp (continuous_id.div_const _))).pow n

private theorem d_le_of_tendsto (N : WeakGleasonNorm G) {a : ℕ → G} {z b : G}
    (ha : Tendsto a atTop (𝓝 z)) {K c : ℝ} (h : ∀ m : ℕ, 1 ≤ m → N.d (a m) b ≤ K / m + c) :
    N.d z b ≤ c := by
  have h1 : Tendsto (fun m => N.nrm ((a m)⁻¹ * b)) atTop (𝓝 (N.nrm (z⁻¹ * b))) :=
    (N.continuous_nrm.tendsto _).comp (ha.inv.mul tendsto_const_nhds)
  have h2 : Tendsto (fun m : ℕ => K / m + c) atTop (𝓝 (0 + c)) :=
    (tendsto_const_div_atTop_nhds_zero_nat K).add tendsto_const_nhds
  rw [zero_add] at h2
  exact le_of_tendsto_of_tendsto h1 h2 (eventually_atTop.2 ⟨1, h⟩)

variable [LocallyCompactSpace G] [T2Space G]

omit [T2Space G] in
private theorem exists_tendsto_of_d_le (N : WeakGleasonNorm G) (a : ℕ → G) (K : ℝ)
    (h : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → N.d (a n) (a m) ≤ K / n + K / m) :
    ∃ z, Tendsto a atTop (𝓝 z) := by
  have hK : 0 ≤ K := by
    have := h 1 1 le_rfl le_rfl
    rw [N.d_self] at this
    norm_num at this
    linarith
  have key : ∀ r : ℝ, 0 < r → ∃ M : ℕ, ∀ n m, M ≤ n → M ≤ m → N.d (a n) (a m) < r := by
    intro r hr
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * K / r)
    have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (div_nonneg (by linarith) hr.le) hM
    have hM1 : 1 ≤ M := by exact_mod_cast hM0
    have hM2 : 2 * K < r * M := by
      rw [div_lt_iff₀ hr] at hM
      linarith
    refine ⟨M, fun n m hn hm => ?_⟩
    have hn' : (M : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
    calc N.d (a n) (a m) ≤ K / n + K / m := h n m (hM1.trans hn) (hM1.trans hm)
      _ ≤ K / M + K / M :=
        add_le_add (div_le_div_of_nonneg_left hK hM0 hn') (div_le_div_of_nonneg_left hK hM0 hm')
      _ = 2 * K / M := by ring
      _ < r := by rw [div_lt_iff₀ hM0]; linarith
  obtain ⟨r₀, hr₀, hc⟩ := N.exists_isCompact
  obtain ⟨M₀, hM₀⟩ := key r₀ hr₀
  have hcpt : IsCompact ((a M₀ * ·) '' {g | N.nrm g ≤ r₀}) := hc.image (continuous_const_mul _)
  have hfreq : ∃ᶠ n in atTop, a n ∈ (a M₀ * ·) '' {g | N.nrm g ≤ r₀} := by
    refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop M₀] with n hn
    exact ⟨(a M₀)⁻¹ * a n, (hM₀ M₀ n le_rfl hn).le, mul_inv_cancel_left _ _⟩
  obtain ⟨z, -, hz⟩ := hcpt.exists_mapClusterPt_of_frequently hfreq
  refine ⟨z, (tendsto_iff_d N).2 fun r hr => ?_⟩
  obtain ⟨M, hM⟩ := key (r / 2) (half_pos hr)
  have hfr := (hz.frequently ((hasBasis_d N z).mem_of_mem (half_pos hr))).and_eventually
    (eventually_ge_atTop M)
  obtain ⟨m, hm1, hm2⟩ := hfr.exists
  filter_upwards [eventually_ge_atTop M] with n hn
  calc N.d z (a n) ≤ N.d z (a m) + N.d (a m) (a n) := N.d_triangle _ _ _
    _ < r / 2 + r / 2 := add_lt_add hm1 (hM m n hm2 hn)
    _ = r := add_halves r

omit [LocallyCompactSpace G] in
private theorem exists_eq_of_local {f : ℝ → G} {T : ℝ} (hT : 0 < T)
    (hc : ∀ t ∈ Ioo (-T) T, ContinuousAt f t)
    (hpow : ∀ (k : ℕ) (s : ℝ), |s| ≤ T → |k * s| ≤ T → f (k * s) = f s ^ k)
    (hneg : ∀ s, |s| ≤ T → f (-s) = (f s)⁻¹) :
    ∃ Z : OneParam G, ∀ t, |t| ≤ T → Z t = f t := by
  have hdiv : ∀ (t : ℝ) (j : ℕ), 1 ≤ j → (|t / j| ≤ T ↔ |t| ≤ j * T) := by
    intro t j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hj', mul_comm]
  have hdiv' : ∀ (t : ℝ) (j : ℕ), 1 ≤ j → (|t / j| < T ↔ |t| < j * T) := by
    intro t j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [abs_div, Nat.abs_cast, div_lt_iff₀ hj', mul_comm]
  obtain ⟨k, hk1, hkT⟩ : ∃ k : ℝ → ℕ, (∀ t, 1 ≤ k t) ∧ ∀ t, |t| < k t * T := by
    refine ⟨fun t => ⌈|t| / T⌉₊ + 1, fun t => Nat.le_add_left 1 _, fun t => ?_⟩
    have h := Nat.le_ceil (|t| / T)
    rw [div_le_iff₀ hT] at h
    push_cast
    nlinarith
  have hf0 : f 0 = 1 := by
    have := hpow 0 0 (by simp [hT.le]) (by simp [hT.le])
    simpa using this
  have hcomb : ∀ (t : ℝ) (j l : ℕ), 1 ≤ j → 1 ≤ l → |t| ≤ j * T →
      f (t / j) = f (t / (l * j : ℕ)) ^ l := by
    intro t j l hj hl htj
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have e : t / j = l * (t / (l * j : ℕ)) := by
      push_cast
      field_simp
    rw [e]
    apply hpow
    · rw [hdiv t (l * j) (Nat.mul_pos hl hj)]
      push_cast
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have hjT : 0 ≤ (j : ℝ) * T := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hl1 hjT]
    · rw [← e, hdiv t j hj]
      exact htj
  set F : ℝ → G := fun t => f (t / k t) ^ k t with hF
  have hwd : ∀ (t : ℝ) (j : ℕ), 1 ≤ j → |t| ≤ j * T → F t = f (t / j) ^ j := by
    intro t j hj htj
    simp only [hF]
    rw [hcomb t (k t) j (hk1 t) hj (hkT t).le, hcomb t j (k t) hj (hk1 t) htj, ← pow_mul,
      ← pow_mul, Nat.mul_comm j (k t)]
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro t₀
    have hj := hk1 t₀
    have hev : ∀ᶠ t in 𝓝 t₀, |t| < k t₀ * T :=
      (continuous_abs.tendsto t₀).eventually (eventually_lt_nhds (hkT t₀))
    have hca : ContinuousAt (fun t => f (t / k t₀) ^ k t₀) t₀ := by
      have hmem : t₀ / k t₀ ∈ Ioo (-T) T := by
        have := (hdiv' t₀ (k t₀) hj).2 (hkT t₀)
        exact ⟨by linarith [neg_abs_le (t₀ / k t₀)], lt_of_le_of_lt (le_abs_self _) this⟩
      exact (ContinuousAt.comp (f := fun t : ℝ => t / (k t₀ : ℝ)) (hc _ hmem)
        ((continuous_id.div_const _).continuousAt)).pow _
    refine hca.congr ?_
    filter_upwards [hev] with t ht
    exact (hwd t (k t₀) hj ht.le).symm
  have hF0 : F 0 = 1 := by
    rw [hwd 0 1 le_rfl (by simp [hT.le])]
    simp [hf0]
  have hnat : ∀ (n : ℕ) (t : ℝ), F (n * t) = F t ^ n := by
    intro n t
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF0]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [hwd t (k t) (hk1 t) (hkT t).le, hwd (n * t) (n * k t) (Nat.mul_pos hn (hk1 t)) ?_]
      · rw [show (n : ℝ) * t / ((n * k t : ℕ) : ℝ) = t / k t by
          push_cast
          exact mul_div_mul_left t _ hn'.ne', ← pow_mul']
      · rw [abs_mul, Nat.abs_cast]
        push_cast
        nlinarith [hkT t, abs_nonneg t]
  have hFneg : ∀ t, F (-t) = (F t)⁻¹ := by
    intro t
    have htj := (hkT t).le
    rw [hwd t (k t) (hk1 t) htj, hwd (-t) (k t) (hk1 t) (by rwa [abs_neg]), neg_div,
      hneg _ ((hdiv t (k t) (hk1 t)).2 htj), inv_pow]
  have hint : ∀ (n : ℤ) (t : ℝ), F (n * t) = F t ^ n := by
    intro n t
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using hnat m t
    · rw [Int.cast_neg, Int.cast_natCast, neg_mul, hFneg, hnat, zpow_neg, zpow_natCast]
  have hadd : ∀ s t, F (s + t) = F s * F t := by
    intro s t
    by_cases ht : t = 0
    · subst ht
      simp [hF0]
    have hd : DenseRange ((fun x : ℝ => x * t) ∘ (fun q : ℚ => (q : ℝ))) :=
      (mul_right_surjective₀ ht).denseRange.comp Rat.denseRange_cast (continuous_mul_const t)
    have := Continuous.ext_on hd (f := fun x => F (x + t)) (g := fun x => F x * F t)
      (hFc.comp (continuous_add_const t)) (hFc.mul continuous_const) ?_
    · exact congrFun this s
    rintro _ ⟨q, rfl⟩
    have hden : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    have e1 : (q : ℝ) * t + t = ((q.num + q.den : ℤ) : ℝ) * (t / q.den) := by
      push_cast
      rw [Rat.cast_def]
      field_simp
    have e2 : (q : ℝ) * t = (q.num : ℝ) * (t / q.den) := by
      rw [Rat.cast_def]
      field_simp
    have e3 : t = (((q.den : ℕ) : ℤ) : ℝ) * (t / q.den) := by
      push_cast
      field_simp
    have h3 := hint q.den (t / q.den)
    rw [← e3] at h3
    show F ((q : ℝ) * t + t) = F ((q : ℝ) * t) * F t
    rw [e1, e2, hint, hint, h3, zpow_add]
  refine ⟨⟨⟨F, hFc⟩, hadd⟩, fun t ht => ?_⟩
  show F t = f t
  rw [hwd t 1 le_rfl (by simpa using ht)]
  simp

private theorem exists_lim (N : GleasonNorm G) {X Y : OneParam G} {T α β : ℝ} (hT : 0 < T)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : (α + β) * T ≤ 1 / (4 * N.C ^ 2))
    (hX : ∀ s, |s| ≤ T → N.nrm (X s) ≤ α * |s|) (hY : ∀ s, |s| ≤ T → N.nrm (Y s) ≤ β * |s|) :
    ∃ Z : OneParam G, ∀ t, |t| ≤ T → Tendsto (tr X Y t) atTop (𝓝 (Z t)) ∧
      ∀ n : ℕ, 1 ≤ n → N.d (Z t) (tr X Y t n) ≤ 4 * N.C ^ 2 * α * β * t ^ 2 / n := by
  have hC := N.C_pos
  have hconv : ∀ t, |t| ≤ T → ∃ z, Tendsto (tr X Y t) atTop (𝓝 z) := fun t ht =>
    exists_tendsto_of_d_le N.toWeakGleasonNorm (tr X Y t) _
      (fun n n' hn hn' => d_tr_le N hα hβ hs hX hY ht n n' hn hn')
  choose! f hf using hconv
  have hbd : ∀ t, |t| ≤ T → ∀ n : ℕ, 1 ≤ n →
      N.d (f t) (tr X Y t n) ≤ 4 * N.C ^ 2 * α * β * t ^ 2 / n := fun t ht n hn =>
    d_le_of_tendsto N.toWeakGleasonNorm (hf t ht)
      (fun m hm => d_tr_le N hα hβ hs hX hY ht m n hm hn)
  have hcont : ∀ t₀ ∈ Ioo (-T) T, ContinuousAt f t₀ := by
    intro t₀ ht₀
    have ht₀' : |t₀| ≤ T := abs_le.2 ⟨ht₀.1.le, ht₀.2.le⟩
    refine (tendsto_iff_d N.toWeakGleasonNorm).2 fun r hr => ?_
    set K := 4 * N.C ^ 2 * α * β * T ^ 2 with hKdef
    have hK : 0 ≤ K := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (3 * K / r)
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hKn : K / ((n + 1 : ℕ) : ℝ) < r / 3 := by
      rw [div_lt_iff₀ hnpos]
      rw [div_lt_iff₀ hr] at hn
      push_cast
      nlinarith
    have hb : ∀ s, |s| ≤ T →
        4 * N.C ^ 2 * α * β * s ^ 2 / ((n + 1 : ℕ) : ℝ) ≤ K / ((n + 1 : ℕ) : ℝ) := by
      intro s hs'
      refine div_le_div_of_nonneg_right ?_ hnpos.le
      have hs2 : s ^ 2 ≤ T ^ 2 := by
        rw [← sq_abs s]
        exact pow_le_pow_left₀ (abs_nonneg s) hs' 2
      rw [hKdef]
      have : 0 ≤ 4 * N.C ^ 2 * α * β := by positivity
      nlinarith
    have h1 : ∀ᶠ t in 𝓝 t₀, N.d (tr X Y t₀ (n + 1)) (tr X Y t (n + 1)) < r / 3 :=
      (tendsto_iff_d N.toWeakGleasonNorm).1 ((continuous_tr X Y (n + 1)).tendsto t₀) (r / 3)
        (by positivity)
    have h2 : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (-T) T := isOpen_Ioo.mem_nhds ht₀
    filter_upwards [h1, h2] with t h1 h2
    have ht : |t| ≤ T := abs_le.2 ⟨h2.1.le, h2.2.le⟩
    have e1 := (hbd t₀ ht₀' (n + 1) hn1).trans (hb t₀ ht₀')
    have e2 := (hbd t ht (n + 1) hn1).trans (hb t ht)
    rw [N.d_comm] at e2
    have t1 := N.d_triangle (f t₀) (tr X Y t₀ (n + 1)) (f t)
    have t2 := N.d_triangle (tr X Y t₀ (n + 1)) (tr X Y t (n + 1)) (f t)
    linarith
  have hpow : ∀ (k : ℕ) (s : ℝ), |s| ≤ T → |k * s| ≤ T → f (k * s) = f s ^ k := by
    intro k s hs' hks
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero, zero_mul, pow_zero]
      have h0 : tr X Y 0 = fun _ => 1 := by
        funext n
        simp [tr, X.map_zero, Y.map_zero]
      have := hf 0 (by simp [hT.le])
      rw [h0] at this
      exact tendsto_nhds_unique this tendsto_const_nhds
    · have h1 : Tendsto (fun n => tr X Y (k * s) (k * n)) atTop (𝓝 (f (k * s))) :=
        (hf _ hks).comp (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id)
      have h2 : (fun n => tr X Y (k * s) (k * n)) = fun n => tr X Y s n ^ k := by
        funext n
        simp only [tr]
        rw [show (k * s) / ((k * n : ℕ) : ℝ) = s / n by
          push_cast
          exact mul_div_mul_left s _ (Nat.cast_ne_zero.2 hk.ne'), ← pow_mul, Nat.mul_comm k n]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 ((hf s hs').pow k)
  have hneg : ∀ s, |s| ≤ T → f (-s) = (f s)⁻¹ := by
    intro s hs'
    have hx : Tendsto (fun n : ℕ => X (s / n)) atTop (𝓝 1) := by
      have := (X.continuous.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat s)
      rwa [X.map_zero] at this
    have h1 : Tendsto (fun n : ℕ => ((X (s / n))⁻¹ * tr X Y s n * X (s / n))⁻¹) atTop
        (𝓝 ((1⁻¹ * f s * 1)⁻¹)) :=
      ((hx.inv.mul (hf s hs')).mul hx).inv
    have h2 : (fun n : ℕ => ((X (s / n))⁻¹ * tr X Y s n * X (s / n))⁻¹) = tr X Y (-s) := by
      funext n
      simp only [tr, neg_div, X.map_neg, Y.map_neg]
      generalize X (s / n) = x
      generalize Y (s / n) = y
      rw [show (x⁻¹ * (x * y) ^ n * x) = (y * x) ^ n by
        rw [show y * x = x⁻¹ * (x * y) * x⁻¹⁻¹ by group, conj_pow, inv_inv], ← inv_pow,
        mul_inv_rev]
    rw [h2, inv_one, one_mul, mul_one] at h1
    exact tendsto_nhds_unique (hf (-s) (by rwa [abs_neg])) h1
  obtain ⟨Z, hZ⟩ := exists_eq_of_local hT hcont hpow hneg
  exact ⟨Z, fun t ht => by rw [hZ t ht]; exact ⟨hf t ht, hbd t ht⟩⟩

private theorem add_bound (N : GleasonNorm G) {X Y : OneParam G} {T α β : ℝ} (hT : 0 < T)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : (α + β) * T ≤ 1 / (4 * N.C ^ 2))
    (hX : ∀ s, |s| ≤ T → N.nrm (X s) ≤ α * |s|) (hY : ∀ s, |s| ≤ T → N.nrm (Y s) ≤ β * |s|) :
    ∀ t, |t| ≤ T → Tendsto (tr X Y t) atTop (𝓝 ((X + Y) t)) ∧
      ∀ n : ℕ, 1 ≤ n → N.d ((X + Y) t) (tr X Y t n) ≤ 4 * N.C ^ 2 * α * β * t ^ 2 / n := by
  obtain ⟨Z, hZ⟩ := exists_lim N hT hα hβ hs hX hY
  have : X + Y = Z := add_eq_of_tendsto (by
    filter_upwards [eventually_abs_le hT] with t ht using (hZ t ht).1)
  rw [this]
  exact hZ

private theorem nrm_add_le (N : GleasonNorm G) {X Y : OneParam G} {T α β : ℝ} (hT : 0 < T)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : (α + β) * T ≤ 1 / (4 * N.C ^ 2))
    (hX : ∀ s, |s| ≤ T → N.nrm (X s) ≤ α * |s|) (hY : ∀ s, |s| ≤ T → N.nrm (Y s) ≤ β * |s|) :
    ∀ s, |s| ≤ T → N.nrm ((X + Y) s) ≤ (α + β) * |s| := by
  intro s hs'
  have h := (add_bound N hT hα hβ hs hX hY s hs').1
  have h2 : N.d ((X + Y) s) 1 ≤ (α + β) * |s| := by
    refine d_le_of_tendsto N.toWeakGleasonNorm h (K := 0) fun m hm => ?_
    have hxm := nrm_div_le N.toWeakGleasonNorm hX hs' hm
    have hym := nrm_div_le N.toWeakGleasonNorm hY hs' hm
    have e : N.d (tr X Y s m) 1 = N.nrm ((X (s / m) * Y (s / m)) ^ m) := by
      simp [WeakGleasonNorm.d, N.nrm_inv, tr]
    rw [e, zero_div, zero_add]
    have h3 := N.nrm_pow_le (X (s / m) * Y (s / m)) m
    have h4 := N.nrm_mul_le (X (s / m)) (Y (s / m))
    have h5 : (m : ℝ) * N.nrm (X (s / m) * Y (s / m)) ≤
        m * (N.nrm (X (s / m)) + N.nrm (Y (s / m))) :=
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    nlinarith
  simpa [WeakGleasonNorm.d, N.nrm_inv] using h2

theorem exists_tendsto_trotter (N : GleasonNorm G) (X Y : OneParam G) :
    ∃ Z : OneParam G, ∀ᶠ t in 𝓝 (0 : ℝ),
      Tendsto (fun n : ℕ => (X (t / n) * Y (t / n)) ^ n) atTop (𝓝 (Z t)) := by
  obtain ⟨T, hT, α, β, γ, hα, hβ, hγ, hs, hX, hY, -⟩ := exists_params N X Y Y
  obtain ⟨Z, hZ⟩ := exists_lim N hT hα hβ (by nlinarith [mul_nonneg hγ hT.le]) hX hY
  exact ⟨Z, by filter_upwards [eventually_abs_le hT] with t ht using (hZ t ht).1⟩

theorem exists_trotter_bound (N : GleasonNorm G) :
    ∃ ε > 0, ∃ K > 0, ∀ X Y : OneParam G, N.supN X ≤ ε → N.supN Y ≤ ε →
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ n : ℕ, 1 ≤ n →
        N.d ((X + Y) t) ((X (t / n) * Y (t / n)) ^ n) ≤ K * N.supN X * N.supN Y / n := by
  have hC := N.C_pos
  have hC1 := N.one_le_C
  have hε : 1 / (8 * N.C ^ 3) ≤ 1 / (4 * N.C ^ 2) :=
    one_div_le_one_div_of_le (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hC1 (sq_nonneg N.C), pow_pos hC 3])
  refine ⟨1 / (8 * N.C ^ 3), by positivity, 4 * N.C ^ 4, by positivity,
    fun X Y hX hY t ht n hn => ?_⟩
  have ha := N.supN_nonneg X
  have hb := N.supN_nonneg Y
  have hlip : ∀ V : OneParam G, N.supN V ≤ 1 / (8 * N.C ^ 3) →
      ∀ s, |s| ≤ 1 → N.nrm (V s) ≤ (N.C * N.supN V) * |s| := by
    intro V hV s hs
    have h := N.nrm_le_mul_nrm_one V.continuous V.map_add hε
      (fun u hu => (N.nrm_le_supN V (abs_le.1 hu)).trans hV) hs
    have h1 := N.nrm_le_supN V (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num)
    have h2 : 0 ≤ N.C * |s| := by positivity
    calc N.nrm (V s) ≤ N.C * |s| * N.nrm (V 1) := h
      _ ≤ N.C * |s| * N.supN V := mul_le_mul_of_nonneg_left h1 h2
      _ = (N.C * N.supN V) * |s| := by ring
  have hs : (N.C * N.supN X + N.C * N.supN Y) * 1 ≤ 1 / (4 * N.C ^ 2) := by
    have e : N.C * (1 / (8 * N.C ^ 3)) + N.C * (1 / (8 * N.C ^ 3)) = 1 / (4 * N.C ^ 2) := by
      field_simp
      ring
    nlinarith [mul_le_mul_of_nonneg_left hX hC.le, mul_le_mul_of_nonneg_left hY hC.le]
  have h := (add_bound N one_pos (by positivity) (by positivity) hs (hlip X hX) (hlip Y hY) t
    (abs_le.2 ht)).2 n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have e : 4 * N.C ^ 2 * (N.C * N.supN X) * (N.C * N.supN Y) * t ^ 2 =
      (4 * N.C ^ 4 * N.supN X * N.supN Y) * t ^ 2 := by ring
  rw [e] at h
  exact h.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) ht2) hn'.le)

theorem add_assoc' (N : GleasonNorm G) (X Y Z : OneParam G) : X + Y + Z = X + (Y + Z) := by
  obtain ⟨T, hT, α, β, γ, hα, hβ, hγ, hs, hX, hY, hZ⟩ := exists_params N X Y Z
  have hC := N.C_pos
  have hC1 := N.one_le_C
  have hρ : 1 / (4 * N.C ^ 2) ≤ N.C⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hC (by nlinarith)
  have hρ2 : 2 * (1 / (4 * N.C ^ 2)) ≤ N.C⁻¹ := by
    rw [← one_div]
    have e : 2 * (1 / (4 * N.C ^ 2)) = 1 / (2 * N.C ^ 2) := by field_simp; ring
    rw [e]
    exact one_div_le_one_div_of_le hC (by nlinarith)
  have hαT := mul_nonneg hα hT.le
  have hβT := mul_nonneg hβ hT.le
  have hγT := mul_nonneg hγ hT.le
  have hsXY : (α + β) * T ≤ 1 / (4 * N.C ^ 2) := by nlinarith
  have hsYZ : (β + γ) * T ≤ 1 / (4 * N.C ^ 2) := by nlinarith
  have hXY := nrm_add_le N hT hα hβ hsXY hX hY
  have hYZ := nrm_add_le N hT hβ hγ hsYZ hY hZ
  have hL := add_bound N hT (add_nonneg hα hβ) hγ (by linarith) hXY hZ
  have hR := add_bound N hT hα (add_nonneg hβ hγ) (by linarith) hX hYZ
  have hXY' := add_bound N hT hα hβ hsXY hX hY
  have hYZ' := add_bound N hT hβ hγ hsYZ hY hZ
  apply eq_of_eventuallyEq
  filter_upwards [eventually_abs_le hT] with t ht
  have hαt : α * |t| ≤ α * T := mul_le_mul_of_nonneg_left ht hα
  have hβt : β * |t| ≤ β * T := mul_le_mul_of_nonneg_left ht hβ
  have hγt : γ * |t| ≤ γ * T := mul_le_mul_of_nonneg_left ht hγ
  have hα0 := mul_nonneg hα (abs_nonneg t)
  have hβ0 := mul_nonneg hβ (abs_nonneg t)
  have hγ0 := mul_nonneg hγ (abs_nonneg t)
  have hbound : ∀ n : ℕ, 1 ≤ n → N.d ((X + Y + Z) t) ((X + (Y + Z)) t) ≤
      (4 * N.C ^ 2 * (α + β) * γ * t ^ 2 + 16 * N.C ^ 3 * α * β * t ^ 2 +
        8 * N.C ^ 3 * β * γ * t ^ 2 + 4 * N.C ^ 2 * α * (β + γ) * t ^ 2) / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hst : |t / n| ≤ T := by
      rw [abs_div, Nat.abs_cast]
      exact le_trans (div_le_self (abs_nonneg t) (by exact_mod_cast hn)) ht
    have hx := nrm_div_le N.toWeakGleasonNorm hX ht hn
    have hy := nrm_div_le N.toWeakGleasonNorm hY ht hn
    have hz := nrm_div_le N.toWeakGleasonNorm hZ ht hn
    have hp := nrm_div_le N.toWeakGleasonNorm hXY ht hn
    have hr := nrm_div_le N.toWeakGleasonNorm hYZ ht hn
    have hP := (hXY' (t / n) hst).2 1 le_rfl
    have hQ := (hYZ' (t / n) hst).2 1 le_rfl
    simp only [tr, Nat.cast_one, div_one, pow_one] at hP hQ
    have e1 := (hL t ht).2 n hn
    have e4 := (hR t ht).2 n hn
    simp only [tr] at e1 e4
    generalize X (t / n) = x at hx hP e4
    generalize Y (t / n) = y at hy hP hQ
    generalize Z (t / n) = z at hz hQ e1
    generalize (X + Y) (t / n) = p at hp hP e1
    generalize (Y + Z) (t / n) = r at hr hQ e4
    have hx0 := N.nrm_nonneg x
    have hy0 := N.nrm_nonneg y
    have hz0 := N.nrm_nonneg z
    have hp0 := N.nrm_nonneg p
    have hr0 := N.nrm_nonneg r
    have hxy := N.nrm_mul_le x y
    have hxyz := N.nrm_mul_le (x * y) z
    have hpz := N.nrm_mul_le p z
    have hxr := N.nrm_mul_le x r
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hst' : α * |t| + β * |t| + γ * |t| ≤ 1 / (4 * N.C ^ 2) := by linarith
    have hA : (n : ℝ) * N.nrm (p * z) ≤ 1 / (4 * N.C ^ 2) := by
      have := mul_le_mul_of_nonneg_left hpz hn'.le
      linarith
    have hB : (n : ℝ) * N.nrm (x * y * z) ≤ 1 / (4 * N.C ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hxyz hn'.le
      have h2 := mul_le_mul_of_nonneg_left hxy hn'.le
      linarith
    have hB' : (n : ℝ) * N.nrm (x * (y * z)) ≤ 1 / (4 * N.C ^ 2) := by rwa [← mul_assoc]
    have hC' : (n : ℝ) * N.nrm (x * r) ≤ 1 / (4 * N.C ^ 2) := by
      have := mul_le_mul_of_nonneg_left hxr hn'.le
      linarith
    have hz1 := le_mul_of_one_le_left hz0 hn1
    have hx1 := le_mul_of_one_le_left hx0 hn1
    have hy1 := le_mul_of_one_le_left hy0 hn1
    have hp1 := le_mul_of_one_le_left hp0 hn1
    have hzC : N.nrm z ≤ N.C⁻¹ := by linarith
    have hpxy : N.d p (x * y) ≤ N.C⁻¹ := by
      have := d_le_nrm_add N.toWeakGleasonNorm p (x * y)
      linarith
    have hAB := N.d_pow_le hA hB
    have hR1 := d_mul_right_le N hzC hpxy
    have hBC := N.d_pow_le hB' hC'
    rw [N.d_mul_left] at hBC
    have hst2 : (t / n) ^ 2 = t ^ 2 / n ^ 2 := div_pow t n 2
    rw [hst2] at hP hQ
    have b2 : N.d ((p * z) ^ n) ((x * y * z) ^ n) ≤ 16 * N.C ^ 3 * α * β * t ^ 2 / n := by
      calc N.d ((p * z) ^ n) ((x * y * z) ^ n) ≤ 2 * N.C * n * N.d (p * z) (x * y * z) := hAB
        _ ≤ 2 * N.C * n * (2 * (4 * N.C ^ 2 * α * β * (t ^ 2 / n ^ 2))) := by
          gcongr
          exact hR1.trans (by linarith)
        _ = 16 * N.C ^ 3 * α * β * t ^ 2 / n := by
          field_simp
          ring
    have b3 : N.d ((x * (y * z)) ^ n) ((x * r) ^ n) ≤ 8 * N.C ^ 3 * β * γ * t ^ 2 / n := by
      calc N.d ((x * (y * z)) ^ n) ((x * r) ^ n) ≤ 2 * N.C * n * N.d (y * z) r := hBC
        _ ≤ 2 * N.C * n * (4 * N.C ^ 2 * β * γ * (t ^ 2 / n ^ 2)) := by
          gcongr
          rw [N.d_comm]
          exact hQ
        _ = 8 * N.C ^ 3 * β * γ * t ^ 2 / n := by
          field_simp
          ring
    rw [N.d_comm] at e4
    rw [← mul_assoc] at b3
    calc N.d ((X + Y + Z) t) ((X + (Y + Z)) t)
        ≤ N.d ((X + Y + Z) t) ((p * z) ^ n) + N.d ((p * z) ^ n) ((x * y * z) ^ n) +
          N.d ((x * y * z) ^ n) ((x * r) ^ n) + N.d ((x * r) ^ n) ((X + (Y + Z)) t) := by
          have h1 := N.d_triangle ((X + Y + Z) t) ((p * z) ^ n) ((x * y * z) ^ n)
          have h2 := N.d_triangle ((X + Y + Z) t) ((x * y * z) ^ n) ((x * r) ^ n)
          have h3 := N.d_triangle ((X + Y + Z) t) ((x * r) ^ n) ((X + (Y + Z)) t)
          linarith
      _ ≤ 4 * N.C ^ 2 * (α + β) * γ * t ^ 2 / n + 16 * N.C ^ 3 * α * β * t ^ 2 / n +
          8 * N.C ^ 3 * β * γ * t ^ 2 / n + 4 * N.C ^ 2 * α * (β + γ) * t ^ 2 / n := by
          gcongr
      _ = _ := by ring
  have hle : N.d ((X + Y + Z) t) ((X + (Y + Z)) t) ≤ 0 :=
    ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat _) (eventually_atTop.2 ⟨1, hbound⟩)
  have h0 : N.nrm (((X + Y + Z) t)⁻¹ * (X + (Y + Z)) t) = 0 :=
    le_antisymm hle (N.d_nonneg _ _)
  exact inv_mul_eq_one.1 (N.nrm_eq_zero_iff.1 h0)

end OneParam

end Bost.LieQuotient.Gleason
