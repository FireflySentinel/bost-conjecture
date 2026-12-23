module

public import Bost.LieQuotient.Gleason.Norm
public import Bost.LieQuotient.Gleason.Conv
public import Bost.LieQuotient.Gleason.Dilation

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Bost.LieQuotient.Gleason

theorem le_mul_of_forall_nat_mul_imp {α β a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (haα : a ≤ α / 2)
    (hβ : 0 ≤ β) (h : ∀ n : ℕ, n * a ≤ α → n * b ≤ β) : b ≤ 2 * β / α * a := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [mul_zero]
    refine le_of_not_gt fun hb => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (β / b)
    have h1 := h n (by simp [hα.le])
    rw [div_lt_iff₀ hb] at hn
    linarith
  · have h1 : (⌊α / a⌋₊ : ℝ) ≤ α / a := Nat.floor_le (by positivity)
    have h2 : α / a < ⌊α / a⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ ha] at h1
    rw [div_lt_iff₀ ha] at h2
    have h3 := h _ h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    rcases le_or_gt b 0 with hb | hb
    · nlinarith
    · nlinarith [mul_lt_mul_of_pos_left h2 hb, mul_le_mul_of_nonneg_left haα hb.le,
        mul_le_mul_of_nonneg_left h3 ha.le]

section tnrm

variable {G : Type*} [Group G] {f : G → ℝ} {M : ℝ}

noncomputable def tnrm (f : G → ℝ) (g : G) : ℝ := ⨆ x, |dlt g f x|

theorem le_tnrm (hM : ∀ x, |f x| ≤ M) (g x : G) : |dlt g f x| ≤ tnrm f g :=
  le_ciSup ⟨2 * M, by rintro _ ⟨y, rfl⟩; exact abs_dlt_le hM g y⟩ x

theorem tnrm_le {g : G} {c : ℝ} (h : ∀ x, |dlt g f x| ≤ c) : tnrm f g ≤ c :=
  ciSup_le h

theorem tnrm_nonneg (hM : ∀ x, |f x| ≤ M) (g : G) : 0 ≤ tnrm f g :=
  (abs_nonneg _).trans (le_tnrm hM g 1)

theorem tnrm_one : tnrm f (1 : G) = 0 := by
  simp [tnrm, dlt]

theorem tnrm_inv (hM : ∀ x, |f x| ≤ M) (g : G) : tnrm f g⁻¹ = tnrm f g := by
  have key : ∀ g : G, tnrm f g⁻¹ ≤ tnrm f g := fun g => tnrm_le fun x => by
    have h := le_tnrm hM g (g * x)
    simp only [dlt, inv_inv, inv_mul_cancel_left] at h ⊢
    rwa [abs_sub_comm] at h
  exact le_antisymm (key g) (by simpa using key g⁻¹)

theorem tnrm_mul (hM : ∀ x, |f x| ≤ M) (g h : G) : tnrm f (g * h) ≤ tnrm f g + tnrm f h :=
  tnrm_le fun x => by
    have h1 := le_tnrm hM g x
    have h2 := le_tnrm hM h (g⁻¹ * x)
    simp only [dlt, mul_inv_rev, mul_assoc] at h1 h2 ⊢
    exact (abs_sub_le _ (f (g⁻¹ * x)) _).trans (add_le_add h1 h2)

theorem tnrm_pow_le (hM : ∀ x, |f x| ≤ M) (g : G) (n : ℕ) : tnrm f (g ^ n) ≤ n * tnrm f g := by
  induction n with
  | zero => simp [tnrm_one]
  | succ n ih =>
    rw [pow_succ]
    calc tnrm f (g ^ n * g) ≤ tnrm f (g ^ n) + tnrm f g := tnrm_mul hM _ _
      _ ≤ n * tnrm f g + tnrm f g := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * tnrm f g := by push_cast; ring

theorem tnrm_comm_le {g h : G} {c₁ c₂ : ℝ} (h₁ : ∀ z, |dlt g (dlt h f) z| ≤ c₁)
    (h₂ : ∀ z, |dlt h (dlt g f) z| ≤ c₂) : tnrm f (g⁻¹ * h⁻¹ * g * h) ≤ c₁ + c₂ :=
  tnrm_le fun w => by
    have e1 := h₁ (h * g * w)
    have e2 := h₂ (h * g * w)
    have k1 : h⁻¹ * (g⁻¹ * (h * g * w)) = (g⁻¹ * h⁻¹ * g * h)⁻¹ * w := by group
    have k2 : g⁻¹ * (h⁻¹ * (h * g * w)) = w := by group
    simp only [dlt] at e1 e2 ⊢
    rw [k1] at e1
    rw [k2] at e2
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

end tnrm

namespace WeakGleasonNorm

variable {G : Type*} [Group G] [TopologicalSpace G] (N : WeakGleasonNorm G) {ε : ℝ}

theorem nrm_le_add_nrm_inv_mul (g x : G) : N.nrm x ≤ N.nrm g + N.nrm (g⁻¹ * x) := by
  simpa using N.nrm_mul_le g (g⁻¹ * x)

noncomputable def bump (ε : ℝ) (x : G) : ℝ := max (1 - N.nrm x / ε) 0

theorem bump_nonneg (x : G) : 0 ≤ N.bump ε x := le_max_right _ _

theorem bump_le_one (hε : 0 < ε) (x : G) : N.bump ε x ≤ 1 :=
  max_le (by have := div_nonneg (N.nrm_nonneg x) hε.le; linarith) zero_le_one

theorem bump_eq_zero (hε : 0 < ε) {x : G} (hx : ε ≤ N.nrm x) : N.bump ε x = 0 :=
  max_eq_right (sub_nonpos.2 ((one_le_div hε).2 hx))

theorem bump_pos (hε : 0 < ε) {x : G} (hx : N.nrm x < ε) : 0 < N.bump ε x :=
  lt_max_of_lt_left (sub_pos.2 ((div_lt_one hε).2 hx))

theorem abs_dlt_bump_le (hε : 0 < ε) (g x : G) : |dlt g (N.bump ε) x| ≤ N.nrm g / ε := by
  have h1 := N.nrm_le_add_nrm_inv_mul g x
  have h2 : N.nrm (g⁻¹ * x) ≤ N.nrm g + N.nrm x := by simpa [N.nrm_inv] using N.nrm_mul_le g⁻¹ x
  simp only [dlt, bump]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 1 - N.nrm x / ε - (1 - N.nrm (g⁻¹ * x) / ε) = (N.nrm (g⁻¹ * x) - N.nrm x) / ε by ring,
    abs_div, abs_of_pos hε]
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem isBump_bump [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (hε : 0 < ε)
    {K : Set G} (hK : IsCompact K) (hsub : ∀ x, N.nrm x < ε → x ∈ K) : IsBump (N.bump ε) :=
  ⟨((continuous_const.sub (N.continuous_nrm.div_const ε)).max continuous_const).measurable,
    ⟨1, fun x => by rw [abs_of_nonneg (N.bump_nonneg x)]; exact N.bump_le_one hε x⟩, K, hK,
    fun x hx => N.bump_eq_zero hε (not_lt.1 fun h => hx (hsub x h))⟩

theorem nonempty_gleasonNorm_of_le (ν : G → ℝ) (ν_nonneg : ∀ g, 0 ≤ ν g) (ν_one : ν 1 = 0)
    (ν_inv : ∀ g, ν g⁻¹ = ν g) (ν_mul : ∀ g h, ν (g * h) ≤ ν g + ν h) {A Φ D B κ : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ g, ν g ≤ A * N.nrm g) (hΦ : 0 < Φ) (hD0 : 0 ≤ D) (hD : D ≤ N.C⁻¹)
    (hD' : ∀ (g : G) (n : ℕ), n * ν g < Φ → n * N.nrm g ≤ D) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hc : ∀ g h, N.nrm g ≤ κ → N.nrm h ≤ κ → ν (g⁻¹ * h⁻¹ * g * h) ≤ B * N.nrm g * N.nrm h) :
    Nonempty (GleasonNorm G) := by
  have hC := N.C_pos
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * D / Φ + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hNK : ∀ g, ν g ≤ Φ / 4 → N.nrm g ≤ K * ν g := by
    intro g hg
    have h := le_mul_of_forall_nat_mul_imp (half_pos hΦ) (ν_nonneg g) (by linarith) hD0
      (b := N.nrm g) fun n hn => hD' g n (by linarith)
    rw [show 2 * D / (Φ / 2) = 4 * D / Φ by rw [div_div_eq_mul_div]; ring] at h
    rw [hK]
    nlinarith [ν_nonneg g]
  obtain ⟨C', hC'⟩ : ∃ C', C' = 1 + (A + 1) * N.C * K + B * K ^ 2 + 4 / Φ + K / κ := ⟨_, rfl⟩
  have t1 : 0 ≤ (A + 1) * N.C * K := mul_nonneg (mul_nonneg (by linarith) hC.le) hK0.le
  have t2 : 0 ≤ B * K ^ 2 := mul_nonneg hB (sq_nonneg K)
  have t3 : 0 ≤ 4 / Φ := div_nonneg (by norm_num) hΦ.le
  have t4 : 0 ≤ K / κ := div_nonneg hK0.le hκ.le
  have hC1 : 1 ≤ C' := by rw [hC']; linarith
  have hC0 : 0 < C' := by linarith
  have hinvΦ : C'⁻¹ ≤ Φ / 4 := by
    rw [inv_le_comm₀ hC0 (by positivity), inv_div, hC']
    linarith
  have hinvκ : K * C'⁻¹ ≤ κ := by
    have h : K / κ ≤ C' := by rw [hC']; linarith
    rw [div_le_iff₀ hκ] at h
    rw [← div_eq_mul_inv, div_le_iff₀ hC0]
    linarith
  refine ⟨{
    nrm := ν
    C := C'
    one_le_C := hC1
    nrm_nonneg := ν_nonneg
    nrm_one := ν_one
    nrm_inv := ν_inv
    nrm_mul_le := ν_mul
    hasBasis := ?_
    escape := ?_
    comm := ?_ }⟩
  · refine N.hasBasis.to_hasBasis
      (fun r hr => ⟨min (Φ / 4) (r / K), lt_min (by positivity) (div_pos hr hK0), fun g hg => ?_⟩)
      (fun r hr => ⟨r / (A + 1), div_pos hr (by linarith), fun g hg => ?_⟩)
    · have hg0 : ν g < min (Φ / 4) (r / K) := hg
      have hg1 : ν g < Φ / 4 := lt_of_lt_of_le hg0 (min_le_left _ _)
      have hg2 : ν g < r / K := lt_of_lt_of_le hg0 (min_le_right _ _)
      rw [lt_div_iff₀ hK0] at hg2
      have := hNK g hg1.le
      show N.nrm g < r
      linarith
    · have hg0 : N.nrm g < r / (A + 1) := hg
      rw [lt_div_iff₀ (by linarith)] at hg0
      show ν g < r
      nlinarith [hA g, N.nrm_nonneg g]
  · intro g n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 := hD' g n (by linarith)
    have h2 := N.escape g n (h1.trans hD)
    show (n : ℝ) * ν g ≤ C' * ν (g ^ n)
    rcases le_or_gt (ν (g ^ n)) (Φ / 4) with h3 | h3
    · have h4 := hNK _ h3
      have h5 := mul_le_mul_of_nonneg_left (hA g) hn0
      have h6 : (n : ℝ) * N.nrm g ≤ N.C * (K * ν (g ^ n)) :=
        h2.trans (mul_le_mul_of_nonneg_left h4 hC.le)
      have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ A + 1)
      have h8 : (A + 1) * N.C * K * ν (g ^ n) ≤ C' * ν (g ^ n) :=
        mul_le_mul_of_nonneg_right (by rw [hC']; linarith) (ν_nonneg _)
      nlinarith [mul_nonneg hn0 (N.nrm_nonneg g)]
    · have := le_mul_of_one_le_left (ν_nonneg (g ^ n)) hC1
      linarith
  · intro g h hg hh
    have hg1 := hNK g (hg.trans hinvΦ)
    have hh1 := hNK h (hh.trans hinvΦ)
    have hgκ : N.nrm g ≤ κ := hg1.trans ((mul_le_mul_of_nonneg_left hg hK0.le).trans hinvκ)
    have hhκ : N.nrm h ≤ κ := hh1.trans ((mul_le_mul_of_nonneg_left hh hK0.le).trans hinvκ)
    have h1 := hc g h hgκ hhκ
    have h2 : B * N.nrm g * N.nrm h ≤ B * (K * ν g) * (K * ν h) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hg1 hB) hh1 (N.nrm_nonneg h)
        (mul_nonneg hB (mul_nonneg hK0.le (ν_nonneg g)))
    have h3 : B * K ^ 2 ≤ C' := by rw [hC']; linarith
    have h4 : B * K ^ 2 * (ν g * ν h) ≤ C' * (ν g * ν h) :=
      mul_le_mul_of_nonneg_right h3 (mul_nonneg (ν_nonneg g) (ν_nonneg h))
    show ν (g⁻¹ * h⁻¹ * g * h) ≤ C' * ν g * ν h
    nlinarith

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsHaarMeasure]

theorem nonempty_gleasonNorm_of_bump {ψ : G → ℝ} {S : Set G} (hε : 0 < ε)
    (hεC : 10 * N.C ^ 2 * ε ≤ 1) (hψ : IsBump ψ) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    (hψz : ∀ x, ε ≤ N.nrm x → ψ x = 0) (hψp : ∀ x, N.nrm x < ε → 0 < ψ x)
    (hψd : ∀ g x, |dlt g ψ x| ≤ N.nrm g / ε) (hS : ∀ x, x ∈ S ↔ N.nrm x < 2 * ε)
    (hSm : MeasurableSet S) (hSf : μ S < ⊤) : Nonempty (GleasonNorm G) := by
  have hC := N.C_pos
  have hCε := mul_nonneg (sq_nonneg N.C) hε.le
  have hψb : ∀ x, |ψ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [hψ0 x], hψ1 x⟩
  have hSc : ∀ y, y ∉ S → 2 * ε ≤ N.nrm y := fun y hy => not_lt.1 (mt (hS y).2 hy)
  have hψd0 : ∀ g y, ε + N.nrm g ≤ N.nrm y → dlt g ψ y = 0 := fun g y hy => by
    have h1 := N.nrm_le_add_nrm_inv_mul g y
    have h0 := N.nrm_nonneg g
    simp only [dlt, hψz y (by linarith), hψz (g⁻¹ * y) (by linarith), sub_self]
  have hm : 0 ≤ μ.real S := measureReal_nonneg
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = conv μ ψ ψ := ⟨_, rfl⟩
  have hφb : ∀ x, |φ x| ≤ μ.real S := fun x => by
    have := abs_integral_le_of_support μ (fun y => ψ y * ψ (y⁻¹ * x)) hSm hSf (c := 1)
      (fun y _ => by rw [abs_mul]; exact (mul_le_mul (hψb y) (hψb _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      (fun y hy => by rw [hψz y (by linarith [hSc y hy]), zero_mul])
    rw [one_mul] at this
    rw [hφ]
    exact this
  have hφ0 : ∀ x, φ x ≠ 0 → N.nrm x < 2 * ε := by
    intro x hx
    by_contra h0
    have h := not_lt.1 h0
    apply hx
    have h' : (fun y => ψ y * ψ (y⁻¹ * x)) = fun _ => 0 := by
      funext y
      rcases le_or_gt ε (N.nrm y) with hy | hy
      · rw [hψz y hy, zero_mul]
      · have := N.nrm_le_add_nrm_inv_mul y x
        rw [hψz (y⁻¹ * x) (by linarith), mul_zero]
    rw [hφ]
    show ∫ y, ψ y * ψ (y⁻¹ * x) ∂μ = 0
    rw [h', integral_zero]
  have hφ1 : 0 < φ 1 := by
    have hi := integrable_conv μ hψ hψ.isBdd 1
    rw [hφ]
    show 0 < ∫ y, ψ y * ψ (y⁻¹ * 1) ∂μ
    rw [integral_pos_iff_support_of_nonneg (fun y => mul_nonneg (hψ0 _) (hψ0 _)) hi]
    refine (Measure.measure_pos_of_mem_nhds μ (N.hasBasis.mem_of_mem hε)).trans_le
      (measure_mono fun y hy => ?_)
    have hy' : N.nrm (y⁻¹ * 1) < ε := by rwa [mul_one, N.nrm_inv]
    exact (mul_pos (hψp y hy) (hψp _ hy')).ne'
  have hν0 : ∀ g, 0 ≤ tnrm φ g := tnrm_nonneg hφb
  have hA : ∀ g, tnrm φ g ≤ 2 * μ.real S / ε * N.nrm g := by
    intro g
    refine tnrm_le fun x => ?_
    rcases lt_or_ge (N.nrm g) ε with hg | hg
    · have h1 := abs_integral_le_of_support μ (fun y => dlt g ψ y * ψ (y⁻¹ * x)) hSm hSf
        (c := N.nrm g / ε)
        (fun y _ => by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hψb _)).trans (hψd g y))
        (fun y hy => by rw [hψd0 g y (by linarith [hSc y hy]), zero_mul])
      rw [hφ, dlt_conv μ hψ hψ.isBdd g]
      refine h1.trans ?_
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hε]
      nlinarith [N.nrm_nonneg g]
    · refine (abs_dlt_le hφb g x).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      nlinarith
  have hD : ∀ (g : G) (n : ℕ), n * tnrm φ g < φ 1 → n * N.nrm g ≤ N.C * (2 * ε) := by
    intro g n hn
    refine N.escape_bound (by rw [le_div_iff₀ (by positivity)]; nlinarith) fun k hk => ?_
    have h1 : tnrm φ (g ^ k) < φ 1 := by
      have := tnrm_pow_le hφb g k
      have : (k : ℝ) * tnrm φ g ≤ n * tnrm φ g :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (hν0 g)
      linarith
    have h2 := le_tnrm hφb (g ^ k) 1
    have h3 : φ ((g ^ k)⁻¹ * 1) ≠ 0 := by
      intro h0
      simp only [dlt] at h2
      rw [h0, sub_zero, abs_of_pos hφ1] at h2
      linarith
    have := hφ0 _ h3
    rw [mul_one, N.nrm_inv] at this
    exact this.le
  have hDC : N.C * (2 * ε) ≤ N.C⁻¹ := by
    rw [← one_div, le_div_iff₀ hC]
    nlinarith
  have hconj : ∀ g y, N.nrm y < 2 * ε → N.nrm g ≤ ε / 2 →
      N.nrm (y⁻¹ * g * y) ≤ 10 * N.C * N.nrm g := by
    intro g y hy hg
    have key := le_mul_of_forall_nat_mul_imp hε (N.nrm_nonneg g) hg
      (mul_nonneg hC.le (by linarith) : 0 ≤ N.C * (5 * ε)) (b := N.nrm (y⁻¹ * g * y))
      fun n hn => N.escape_bound (by rw [le_div_iff₀ (by positivity)]; nlinarith) fun k hk => by
        have e : (y⁻¹ * g * y) ^ k = y⁻¹ * g ^ k * y := by
          simpa using conj_pow (a := y⁻¹) (b := g) (i := k)
        rw [e]
        have h1 := N.nrm_mul_le (y⁻¹ * g ^ k) y
        have h2 := N.nrm_mul_le y⁻¹ (g ^ k)
        have h3 := N.nrm_pow_le g k
        have h4 : (k : ℝ) * N.nrm g ≤ n * N.nrm g :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (N.nrm_nonneg g)
        rw [N.nrm_inv] at h2
        linarith
    rwa [show 2 * (N.C * (5 * ε)) / ε = 10 * N.C by rw [div_eq_iff hε.ne']; ring] at key
  have hdd : ∀ g h z, N.nrm g ≤ ε / 2 → N.nrm h ≤ ε / 2 →
      |dlt g (dlt h φ) z| ≤ N.nrm h / ε * (10 * N.C * N.nrm g / ε) * μ.real S := by
    intro g h z hg hh
    rw [hφ, dlt_conv μ hψ hψ.isBdd h, dlt_conv_eq_integral μ (hψ.dlt h) hψ.isBdd g z]
    refine abs_integral_le_of_support μ _ hSm hSf (fun y hy => ?_) (fun y hy => ?_)
    · rw [abs_mul]
      refine mul_le_mul (hψd h y) ((hψd _ _).trans ?_) (abs_nonneg _)
        (div_nonneg (N.nrm_nonneg h) hε.le)
      exact div_le_div_of_nonneg_right (hconj g y ((hS y).1 hy) hg) hε.le
    · rw [hψd0 h y (by linarith [hSc y hy]), zero_mul]
  have hcomm : ∀ g h, N.nrm g ≤ ε / 2 → N.nrm h ≤ ε / 2 →
      tnrm φ (g⁻¹ * h⁻¹ * g * h) ≤ 20 * N.C * μ.real S / ε ^ 2 * N.nrm g * N.nrm h := by
    intro g h hg hh
    refine (tnrm_comm_le (fun z => hdd g h z hg hh) (fun z => hdd h g z hh hg)).trans (le_of_eq ?_)
    field_simp
    ring
  exact N.nonempty_gleasonNorm_of_le (tnrm φ) hν0 tnrm_one (tnrm_inv hφb) (tnrm_mul hφb)
    (div_nonneg (mul_nonneg zero_le_two hm) hε.le) hA hφ1 (mul_nonneg hC.le (by linarith)) hDC hD
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) hm) (sq_nonneg ε)) (half_pos hε)
    hcomm

end WeakGleasonNorm

theorem WeakGleasonNorm.exists_gleasonNorm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (N : WeakGleasonNorm G) : Nonempty (GleasonNorm G) := by
  borelize G
  have hC := N.C_pos
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨r, hr, hrK⟩ := N.hasBasis.mem_iff.1 hK1
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min r (1 / (10 * N.C ^ 2)) / 2 := ⟨_, rfl⟩
  have hr' : 0 < min r (1 / (10 * N.C ^ 2)) := lt_min hr (by positivity)
  have hε : 0 < ε := by rw [hεdef]; exact half_pos hr'
  have h2ε : 2 * ε ≤ r := by rw [hεdef]; linarith [min_le_left r (1 / (10 * N.C ^ 2))]
  have hεC : 10 * N.C ^ 2 * ε ≤ 1 := by
    have h := min_le_right r (1 / (10 * N.C ^ 2))
    rw [le_div_iff₀ (by positivity)] at h
    rw [hεdef]
    nlinarith [mul_nonneg (sq_nonneg N.C) hr'.le]
  have hsub : ∀ x, N.nrm x < 2 * ε → x ∈ K := fun x hx => hrK (lt_of_lt_of_le hx h2ε)
  exact N.nonempty_gleasonNorm_of_bump Measure.haar hε hεC
    (N.isBump_bump hε hK fun x hx => hsub x (by linarith)) N.bump_nonneg (N.bump_le_one hε)
    (fun x => N.bump_eq_zero hε) (fun x => N.bump_pos hε) (N.abs_dlt_bump_le hε)
    (S := {x | N.nrm x < 2 * ε}) (fun x => Iff.rfl)
    (measurableSet_lt N.continuous_nrm.measurable measurable_const)
    ((measure_mono hsub).trans_lt hK.measure_lt_top)

end Bost.LieQuotient.Gleason
