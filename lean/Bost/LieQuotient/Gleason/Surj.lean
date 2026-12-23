module

public import Bost.LieQuotient.Gleason.Topology

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason

namespace WeakGleasonNorm

variable {G : Type*} [Group G] [TopologicalSpace G] (N : WeakGleasonNorm G)

private theorem nrm_zpow_le (g : G) (z : ℤ) : N.nrm (g ^ z) ≤ |(z : ℝ)| * N.nrm g := by
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
  · simpa using N.nrm_pow_le g m
  · simpa [N.nrm_inv] using N.nrm_pow_le g m

private theorem tendsto_one_of_nrm {ι : Type*} {l : Filter ι} {f : ι → G}
    (h : Tendsto (fun i => N.nrm (f i)) l (𝓝 0)) : Tendsto f l (𝓝 1) :=
  N.hasBasis.tendsto_right_iff.mpr fun _ hr => h.eventually_lt_const hr

end WeakGleasonNorm

namespace OneParam

private theorem exists_tendsto_zpow_floor {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (N : WeakGleasonNorm G) {ε ρ : ℝ} (hε : 0 < ε)
    (hερ : 2 * ε ≤ ρ) (hρ : IsCompact {g : G | N.nrm g ≤ ρ}) (k : ℕ → G) (M : ℕ → ℕ)
    (hk : Tendsto (fun n => N.nrm (k n)) atTop (𝓝 0)) (hM : ∀ n, (M n : ℝ) * N.nrm (k n) ≤ ε)
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) :
    ∃ φ : OneParam G, (∀ t : ℝ, Tendsto (fun n => k n ^ ⌊t * M n⌋) 𝒰 (𝓝 (φ t))) ∧
      ∀ t : ℝ, N.nrm (φ t) ≤ ε * |t| := by
  have hk𝒰 := hk.mono_left h𝒰
  have hbd : ∀ (t : ℝ) n, N.nrm (k n ^ ⌊t * M n⌋) ≤ ε * |t| + N.nrm (k n) := by
    intro t n
    have h1 := Int.floor_le (t * M n)
    have h2 := Int.lt_floor_add_one (t * M n)
    have hx : |t * M n| = |t| * M n := by rw [abs_mul, Nat.abs_cast]
    have h3 : |(⌊t * M n⌋ : ℝ)| ≤ |t| * M n + 1 := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (t * M n), le_abs_self (t * M n)]
    calc N.nrm (k n ^ ⌊t * M n⌋) ≤ |(⌊t * M n⌋ : ℝ)| * N.nrm (k n) := N.nrm_zpow_le _ _
      _ ≤ (|t| * M n + 1) * N.nrm (k n) := mul_le_mul_of_nonneg_right h3 (N.nrm_nonneg _)
      _ = |t| * (M n * N.nrm (k n)) + N.nrm (k n) := by ring
      _ ≤ |t| * ε + N.nrm (k n) := by
        linarith [mul_le_mul_of_nonneg_left (hM n) (abs_nonneg t)]
      _ = ε * |t| + N.nrm (k n) := by ring
  have hstep : ∀ {s t : ℝ} {a b : G}, Tendsto (fun n => k n ^ ⌊s * M n⌋) 𝒰 (𝓝 a) →
      Tendsto (fun n => k n ^ ⌊t * M n⌋) 𝒰 (𝓝 b) →
      Tendsto (fun n => k n ^ ⌊(s + t) * M n⌋) 𝒰 (𝓝 (a * b)) := by
    intro s t a b ha hb
    have hδ : Tendsto (fun n => k n ^ (⌊(s + t) * M n⌋ - ⌊s * M n⌋ - ⌊t * M n⌋)) 𝒰 (𝓝 1) := by
      refine N.tendsto_one_of_nrm (squeeze_zero (fun n => N.nrm_nonneg _) (fun n => ?_) hk𝒰)
      have h1 := Int.le_floor_add (s * M n) (t * M n)
      have h2 := Int.le_floor_add_floor (s * M n) (t * M n)
      rw [← add_mul] at h1 h2
      have h3 : |(⌊(s + t) * M n⌋ - ⌊s * M n⌋ - ⌊t * M n⌋ : ℤ)| ≤ 1 :=
        abs_le.mpr ⟨by omega, by omega⟩
      have h4 : |((⌊(s + t) * M n⌋ - ⌊s * M n⌋ - ⌊t * M n⌋ : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast h3
      calc _ ≤ _ := N.nrm_zpow_le _ _
        _ ≤ 1 * N.nrm (k n) := mul_le_mul_of_nonneg_right h4 (N.nrm_nonneg _)
        _ = N.nrm (k n) := one_mul _
    have h := (ha.mul hb).mul hδ
    rw [mul_one] at h
    refine h.congr fun n => ?_
    rw [← zpow_add, ← zpow_add]
    congr 1
    ring
  have hbase : ∀ t : ℝ, |t| ≤ 1 → ∃ x, Tendsto (fun n => k n ^ ⌊t * M n⌋) 𝒰 (𝓝 x) := by
    intro t ht
    have hev : {g : G | N.nrm g ≤ ρ} ∈ 𝒰.map fun n => k n ^ ⌊t * M n⌋ := by
      rw [Ultrafilter.mem_map, ← Ultrafilter.mem_coe]
      filter_upwards [hk𝒰.eventually_lt_const hε] with n hn
      show N.nrm (k n ^ ⌊t * M n⌋) ≤ ρ
      have h1 := hbd t n
      have h2 : ε * |t| ≤ ε := mul_le_of_le_one_right hε.le ht
      linarith
    obtain ⟨x, -, hx⟩ := hρ.ultrafilter_le_nhds' _ hev
    rw [Ultrafilter.coe_map] at hx
    exact ⟨x, hx⟩
  have hall : ∀ m : ℕ, ∀ t : ℝ, |t| ≤ 2 ^ m → ∃ x, Tendsto (fun n => k n ^ ⌊t * M n⌋) 𝒰 (𝓝 x) := by
    intro m
    induction m with
    | zero => intro t ht; exact hbase t (by simpa using ht)
    | succ m ih =>
      intro t ht
      rw [pow_succ] at ht
      obtain ⟨a, ha⟩ := ih (t / 2) (by rw [abs_div, abs_two]; linarith)
      refine ⟨a * a, ?_⟩
      have := hstep ha ha
      rwa [add_halves] at this
  have hex : ∀ t : ℝ, ∃ x, Tendsto (fun n => k n ^ ⌊t * M n⌋) 𝒰 (𝓝 x) := fun t =>
    let ⟨m, hm⟩ := pow_unbounded_of_one_lt |t| (one_lt_two : (1 : ℝ) < 2)
    hall m t hm.le
  choose φ hφ using hex
  have hadd : ∀ s t, φ (s + t) = φ s * φ t := fun s t =>
    tendsto_nhds_unique (hφ (s + t)) (hstep (hφ s) (hφ t))
  have hnrm : ∀ t : ℝ, N.nrm (φ t) ≤ ε * |t| := by
    intro t
    have h1 : Tendsto (fun n => N.nrm (k n ^ ⌊t * M n⌋) - N.nrm (k n)) 𝒰
        (𝓝 (N.nrm (φ t) - 0)) :=
      ((N.continuous_nrm.tendsto _).comp (hφ t)).sub hk𝒰
    have h2 := le_of_tendsto (b := ε * |t|) h1
      (Eventually.of_forall fun n => by linarith [hbd t n])
    linarith
  have hcont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro t
    have h1 : Tendsto (fun s => φ (s - t)) (𝓝 t) (𝓝 1) := by
      refine N.tendsto_one_of_nrm
        (squeeze_zero (fun s => N.nrm_nonneg _) (fun s => hnrm (s - t)) ?_)
      have : Continuous fun s : ℝ => ε * |s - t| := by fun_prop
      simpa using this.tendsto t
    have h2 := (tendsto_const_nhds (x := φ t)).mul h1
    rw [mul_one] at h2
    refine h2.congr fun s => ?_
    rw [← hadd]
    congr 1
    ring
  exact ⟨⟨⟨φ, hcont⟩, hadd⟩, hφ, hnrm⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G]

theorem image_mem_nhdsWithin (N : GleasonNorm G) (U : Subgroup G) (hU : IsClosed (U : Set G))
    {V : Set (OneParam G)} (hV : V ∈ 𝓝 (0 : OneParam G)) :
    (fun X : OneParam G => X 1) '' (V ∩ {X | ∀ t, X t ∈ U}) ∈ 𝓝[(U : Set G)] 1 := by
  have hC := N.C_pos
  obtain ⟨r₁, hr₁, hr₁V⟩ := exists_supN_subset N hV
  obtain ⟨r₀, hr₀, hr₀c⟩ := exists_isCompact_supN N
  obtain ⟨εT, hεT, KT, hKT, hT⟩ := exists_trotter_bound N
  obtain ⟨ρ, hρ, hρc⟩ := N.exists_isCompact
  obtain ⟨r, hr, hrr₁, hrr₀, hrC⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₁ ∧ r ≤ r₀ ∧ r ≤ 1 / (4 * N.C ^ 2) :=
    ⟨min r₁ (min r₀ (1 / (4 * N.C ^ 2))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε, hε, hεC, hεT', hερ⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / (4 * N.C ^ 2) ∧ ε ≤ εT ∧ 2 * ε ≤ ρ := by
    refine ⟨min (1 / (4 * N.C ^ 2)) (min εT (ρ / 2)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have : min (1 / (4 * N.C ^ 2)) (min εT (ρ / 2)) ≤ ρ / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hT1 : ∀ X Y : OneParam G, N.supN X ≤ εT → N.supN Y ≤ εT → ∀ t ∈ Icc (-1 : ℝ) 1,
      N.d ((X + Y) t) (X t * Y t) ≤ KT * N.supN X * N.supN Y := by
    intro X Y hX hY t ht
    simpa using hT X Y hX hY t ht 1 le_rfl
  have hev : ∀ t : ℝ, Continuous fun X : OneParam G => X t := fun t =>
    (continuous_eval_const (F := C(ℝ, G)) t).comp isEmbedding_toContinuousMap.continuous
  set K := {X : OneParam G | N.supN X ≤ r}
  set L := {X : OneParam G | ∀ t, X t ∈ U} with hLdef
  have hLc : IsClosed L := by
    have : L = ⋂ t, (fun X : OneParam G => X t) ⁻¹' (U : Set G) := by
      ext X
      simp [hLdef]
    rw [this]
    exact isClosed_iInter fun t => hU.preimage (hev t)
  set E := (fun X : OneParam G => X 1) '' (K ∩ L)
  have hEc : IsCompact E := ((hr₀c r hrr₀).inter_right hLc).image (hev 1)
  have h1E : (1 : G) ∈ E := by
    refine ⟨0, ⟨?_, fun t => by simp⟩, rfl⟩
    show N.supN 0 ≤ r
    exact N.supN_le fun t _ => by simpa [N.nrm_one] using hr.le
  refine Filter.mem_of_superset ?_
    (image_mono (inter_subset_inter_left _ fun X (hX : N.supN X ≤ r) => hr₁V (hX.trans hrr₁)))
  by_contra hE
  rw [nhdsWithin, (N.hasBasis.inf_principal _).mem_iff] at hE
  simp only [not_exists, not_and, not_subset] at hE
  have hE' : ∀ n : ℕ, ∃ x : G, N.nrm x < 1 / ((n : ℝ) + 1) ∧ x ∈ U ∧ x ∉ E := by
    intro n
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := hE (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, hx1, hx2, hx3⟩
  choose g hgn hgU hgE using hE'
  have hmin : ∀ n, ∃ y ∈ E, IsMinOn (fun x => N.d (g n) x) E y := fun n =>
    hEc.exists_isMinOn ⟨1, h1E⟩
      (N.continuous_nrm.comp (continuous_const.mul continuous_id)).continuousOn
  choose h hhE hhmin using hmin
  have hψ : ∀ n, ∃ X ∈ K ∩ L, X 1 = h n := fun n => hhE n
  choose ψ hψKL hψ1 using hψ
  obtain ⟨k, hk⟩ : ∃ k : ℕ → G, ∀ n, k n = (h n)⁻¹ * g n := ⟨_, fun n => rfl⟩
  have hgk : ∀ n, g n = h n * k n := fun n => by rw [hk, mul_inv_cancel_left]
  have hhU : ∀ n, h n ∈ U := fun n => by
    rw [← hψ1 n]
    exact (hψKL n).2 1
  have hkU : ∀ n, k n ∈ U := fun n => by
    rw [hk]
    exact U.mul_mem (U.inv_mem (hhU n)) (hgU n)
  have hdk : ∀ n, N.d (g n) (h n) = N.nrm (k n) := fun n => by
    rw [N.d_comm, hk]
    rfl
  have hkg : ∀ n, N.nrm (k n) ≤ N.nrm (g n) := by
    intro n
    have : N.d (g n) (h n) ≤ N.d (g n) 1 := isMinOn_iff.mp (hhmin n) 1 h1E
    rwa [hdk, WeakGleasonNorm.d, mul_one, N.nrm_inv] at this
  have hhg : ∀ n, N.nrm (h n) ≤ 2 * N.nrm (g n) := by
    intro n
    have h1 : h n = g n * (k n)⁻¹ := by rw [hgk n, mul_inv_cancel_right]
    rw [h1]
    linarith [N.nrm_mul_le (g n) (k n)⁻¹, N.nrm_inv (k n), hkg n]
  have hkpos : ∀ n, 0 < N.nrm (k n) := by
    intro n
    refine lt_of_le_of_ne (N.nrm_nonneg _) (Ne.symm fun h0 => hgE n ?_)
    rw [N.nrm_eq_zero_iff] at h0
    rw [hgk n, h0, mul_one]
    exact hhE n
  have hgt : Tendsto (fun n => N.nrm (g n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => N.nrm_nonneg _) (fun n => (hgn n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hkt : Tendsto (fun n => N.nrm (k n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => N.nrm_nonneg _) hkg hgt
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ → ℕ, ∀ n, M n = ⌊ε / N.nrm (k n)⌋₊ := ⟨_, fun n => rfl⟩
  have hM : ∀ n, (M n : ℝ) * N.nrm (k n) ≤ ε := by
    intro n
    rw [hMdef, ← le_div_iff₀ (hkpos n)]
    exact Nat.floor_le (div_nonneg hε.le (N.nrm_nonneg _))
  have hM' : ∀ n, ε < ((M n : ℝ) + 1) * N.nrm (k n) := by
    intro n
    rw [hMdef, ← div_lt_iff₀ (hkpos n)]
    exact Nat.lt_floor_add_one _
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩
  obtain ⟨φ, hφt, hφn⟩ :=
    exists_tendsto_zpow_floor N.toWeakGleasonNorm hε hερ hρc k M hkt hM 𝒰 h𝒰
  have hφU : ∀ t, φ t ∈ U := fun t =>
    hU.mem_of_tendsto (hφt t) (Eventually.of_forall fun n => U.zpow_mem (hkU n) _)
  have hφ1 : Tendsto (fun n => k n ^ M n) 𝒰 (𝓝 (φ 1)) := by
    simpa using hφt 1
  have hdd : Tendsto (fun n => N.d (k n ^ M n) (φ 1)) 𝒰 (𝓝 0) := by
    have := (N.continuous_nrm.tendsto _).comp (hφ1.inv.mul (tendsto_const_nhds (x := φ 1)))
    simpa [Function.comp_def, WeakGleasonNorm.d, N.nrm_one] using this
  have hfin : ∀ᶠ n in (𝒰 : Filter ℕ), N.nrm (g n) < ε ∧ N.nrm (g n) < εT / (2 * N.C) ∧
      N.nrm (g n) < 1 ∧ N.nrm (g n) < r / (2 * N.C + 2 + 4 * KT * N.C) ∧
      N.nrm (g n) < 1 / (8 * KT * N.C) ∧ N.d (k n ^ M n) (φ 1) < ε / (8 * N.C) := by
    have hu := hgt.mono_left h𝒰
    filter_upwards [hu.eventually_lt_const hε,
      hu.eventually_lt_const (by positivity : (0 : ℝ) < εT / (2 * N.C)),
      hu.eventually_lt_const one_pos,
      hu.eventually_lt_const (by positivity : (0 : ℝ) < r / (2 * N.C + 2 + 4 * KT * N.C)),
      hu.eventually_lt_const (by positivity : (0 : ℝ) < 1 / (8 * KT * N.C)),
      hdd.eventually_lt_const (by positivity : (0 : ℝ) < ε / (8 * N.C))]
      with n h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨n, ha1, ha2, ha3, ha4, ha5, ha6⟩ := hfin.exists
  have hg0 := N.nrm_nonneg (g n)
  have hkε : N.nrm (k n) < ε := lt_of_le_of_lt (hkg n) ha1
  have hMpos : (0 : ℝ) < M n := by
    by_contra hneg
    have : ((M n : ℝ) + 1) * N.nrm (k n) ≤ 1 * N.nrm (k n) :=
      mul_le_mul_of_nonneg_right (by linarith) (N.nrm_nonneg _)
    linarith [hM' n]
  have hM1 : (1 : ℝ) ≤ M n := Nat.one_le_cast.mpr (Nat.cast_pos.mp hMpos)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (M n : ℝ)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ inv_pos.mpr hMpos
  have hc1 : c ≤ 1 := hc ▸ inv_le_one_of_one_le₀ hM1
  have hMc : (M n : ℝ) * c = 1 := hc ▸ mul_inv_cancel₀ hMpos.ne'
  obtain ⟨Y, hY⟩ : ∃ Y : OneParam G, Y = c • φ := ⟨_, rfl⟩
  have hYt : ∀ t, Y t = φ (c * t) := fun t => by rw [hY]; rfl
  have hYU : ∀ t, Y t ∈ U := fun t => by rw [hYt]; exact hφU _
  have hsY : N.supN Y ≤ ε * c := by
    apply N.supN_le
    intro t ht
    rw [hYt]
    have h1 := hφn (c * t)
    have hta : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
    rw [abs_mul, abs_of_pos hc0] at h1
    calc N.nrm (φ (c * t)) ≤ ε * (c * |t|) := h1
      _ ≤ ε * (c * 1) := by gcongr
      _ = ε * c := by ring
  have hεc : ε * c < 2 * N.nrm (k n) := by
    have h1 := hM' n
    have h2 := hkpos n
    rw [hc, ← div_eq_mul_inv, div_lt_iff₀ hMpos]
    have h3 : N.nrm (k n) ≤ M n * N.nrm (k n) := le_mul_of_one_le_left (N.nrm_nonneg _) hM1
    linarith
  have hsψ : N.supN (ψ n) ≤ N.C * N.nrm (h n) := by
    apply N.supN_le
    intro t ht
    have hta : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
    have hbd : ∀ s, |s| ≤ 1 → N.nrm (ψ n s) ≤ r := fun s hs =>
      (N.nrm_le_supN (ψ n) (abs_le.mp hs)).trans (hψKL n).1
    have h1 := N.nrm_le_mul_nrm_one (ψ n).continuous (ψ n).map_add hrC hbd hta
    rw [hψ1 n] at h1
    calc N.nrm (ψ n t) ≤ N.C * |t| * N.nrm (h n) := h1
      _ ≤ N.C * 1 * N.nrm (h n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hta hC.le) (N.nrm_nonneg _)
      _ = N.C * N.nrm (h n) := by ring
  have hψ0 := N.supN_nonneg (ψ n)
  have hY0 := N.supN_nonneg Y
  have hsψ' : N.supN (ψ n) ≤ 2 * N.C * N.nrm (g n) := by
    have := mul_le_mul_of_nonneg_left (hhg n) hC.le
    linarith
  have hsY' : N.supN Y ≤ 2 * N.nrm (g n) := by linarith [hkg n]
  have hψT : N.supN (ψ n) ≤ εT := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * N.C)).mp ha2
    linarith
  have hYT : N.supN Y ≤ εT := by
    have := mul_le_mul_of_nonneg_left hc1 hε.le
    linarith
  have hXL : ψ n + Y ∈ L := fun t => add_apply_mem N hU (hψKL n).2 hYU t
  have hXK : ψ n + Y ∈ K := by
    show N.supN (ψ n + Y) ≤ r
    apply N.supN_le
    intro t ht
    have h1 := hT1 (ψ n) Y hψT hYT t ht
    have h2 := N.d_triangle 1 (ψ n t * Y t) ((ψ n + Y) t)
    rw [N.d_one_left, N.d_one_left, N.d_comm (ψ n t * Y t)] at h2
    have h3 := N.nrm_mul_le (ψ n t) (Y t)
    have h4 := N.nrm_le_supN (ψ n) ht
    have h5 := N.nrm_le_supN Y ht
    have e1 : N.supN (ψ n) * N.supN Y ≤ (2 * N.C * N.nrm (g n)) * (2 * N.nrm (g n)) :=
      mul_le_mul hsψ' hsY' hY0 (by positivity)
    have e2 : (2 * N.C * N.nrm (g n)) * (2 * N.nrm (g n)) ≤ 4 * N.C * N.nrm (g n) := by
      have : N.nrm (g n) * N.nrm (g n) ≤ N.nrm (g n) := mul_le_of_le_one_left hg0 ha3.le
      calc (2 * N.C * N.nrm (g n)) * (2 * N.nrm (g n)) = 4 * N.C * (N.nrm (g n) * N.nrm (g n)) := by
            ring
        _ ≤ 4 * N.C * N.nrm (g n) := mul_le_mul_of_nonneg_left this (by positivity)
    have e3 : KT * N.supN (ψ n) * N.supN Y ≤ KT * (4 * N.C * N.nrm (g n)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (e1.trans e2) hKT.le
    have ha4' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * N.C + 2 + 4 * KT * N.C)).mp ha4
    linarith
  have hX1E : (ψ n + Y) 1 ∈ E := ⟨ψ n + Y, ⟨hXK, hXL⟩, rfl⟩
  have hle : N.d (g n) (h n) ≤ N.d (g n) ((ψ n + Y) 1) := isMinOn_iff.mp (hhmin n) _ hX1E
  rw [hdk] at hle
  have hY1 : Y 1 = φ c := by rw [hYt, mul_one]
  have hφc : N.nrm (φ c) ≤ ε * c := by simpa [abs_of_pos hc0] using hφn c
  have hpow : φ c ^ M n = φ 1 := by rw [← map_natCast_mul, hMc]
  have hd1 : (M n : ℝ) * N.d (k n) (φ c) ≤ 2 * N.C * N.d (k n ^ M n) (φ 1) := by
    rw [← hpow]
    apply N.le_d_pow
    · exact (hM n).trans hεC
    · calc (M n : ℝ) * N.nrm (φ c) ≤ M n * (ε * c) :=
            mul_le_mul_of_nonneg_left hφc (Nat.cast_nonneg _)
        _ = ε := by rw [mul_left_comm, hMc, mul_one]
        _ ≤ _ := hεC
  have hd2 : N.d (k n) (φ c) ≤ c * (2 * N.C * N.d (k n ^ M n) (φ 1)) := by
    have := mul_le_mul_of_nonneg_left hd1 hc0.le
    rwa [← mul_assoc, mul_comm c, hMc, one_mul] at this
  have hd3 : N.d (g n) (h n * Y 1) = N.d (k n) (φ c) := by
    rw [hgk n, N.d_mul_left, hY1]
  have hd4 : N.d (h n * Y 1) ((ψ n + Y) 1) ≤ KT * N.supN (ψ n) * N.supN Y := by
    rw [N.d_comm, ← hψ1 n]
    exact hT1 (ψ n) Y hψT hYT 1 ⟨by norm_num, le_rfl⟩
  have hsψY : KT * N.supN (ψ n) * N.supN Y ≤ c * (KT * N.C * ε * N.nrm (h n)) := by
    have e1 : N.supN (ψ n) * N.supN Y ≤ (N.C * N.nrm (h n)) * (ε * c) :=
      mul_le_mul hsψ hsY hY0 (mul_nonneg hC.le (N.nrm_nonneg _))
    calc KT * N.supN (ψ n) * N.supN Y = KT * (N.supN (ψ n) * N.supN Y) := by ring
      _ ≤ KT * ((N.C * N.nrm (h n)) * (ε * c)) := mul_le_mul_of_nonneg_left e1 hKT.le
      _ = c * (KT * N.C * ε * N.nrm (h n)) := by ring
  have ha5' : 8 * KT * N.C * N.nrm (g n) < 1 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * KT * N.C)).mp ha5
    linarith
  have ha6' : 8 * N.C * N.d (k n ^ M n) (φ 1) < ε := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * N.C)).mp ha6
    linarith
  have hB : 2 * N.C * N.d (k n ^ M n) (φ 1) + KT * N.C * ε * N.nrm (h n) < ε / 2 := by
    have e1 : KT * N.C * ε * N.nrm (h n) ≤ KT * N.C * ε * (2 * N.nrm (g n)) :=
      mul_le_mul_of_nonneg_left (hhg n) (by positivity)
    have e2 := mul_lt_mul_of_pos_left ha5' hε
    linarith
  have htri := N.d_triangle (g n) (h n * Y 1) ((ψ n + Y) 1)
  rw [hd3] at htri
  have hfinal : N.d (g n) ((ψ n + Y) 1) < N.nrm (k n) := by
    calc N.d (g n) ((ψ n + Y) 1)
        ≤ c * (2 * N.C * N.d (k n ^ M n) (φ 1)) + c * (KT * N.C * ε * N.nrm (h n)) := by
          linarith
      _ = c * (2 * N.C * N.d (k n ^ M n) (φ 1) + KT * N.C * ε * N.nrm (h n)) := by ring
      _ < c * (ε / 2) := mul_lt_mul_of_pos_left hB hc0
      _ < N.nrm (k n) := by linarith
  linarith

end OneParam

end Bost.LieQuotient.Gleason
