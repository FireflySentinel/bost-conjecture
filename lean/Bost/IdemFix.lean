module

public import Bost.KDefs

@[expose] public section

open scoped BigOperators Matrix Topology

noncomputable section


namespace Bost

def tc : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 * n + 1).choose (n + 1)

@[simp] theorem tc_zero : tc 0 = 0 := rfl

theorem tc_succ_le (n : ℕ) : tc (n + 1) ≤ 4 ^ n := by
  rw [tc, Nat.choose_symm_half]; exact Nat.choose_middle_le_pow n

theorem tc_le (n : ℕ) : tc n ≤ 4 ^ n := by
  cases n with
  | zero => simp
  | succ n => exact (tc_succ_le n).trans (Nat.pow_le_pow_right (by norm_num) n.le_succ)

theorem two_mul_tc_succ (n : ℕ) : 2 * tc (n + 1) = (n + 1).centralBinom := by
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
    Nat.choose_succ_succ', ← Nat.choose_symm_half, tc, two_mul]

def ec : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 ^ n

open PowerSeries in
theorem tc_conv (n : ℕ) : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, tc x.1 * tc x.2 + tc n = ec n := by
  let B : ℚ⟦X⟧ := PowerSeries.mk fun n => (n.centralBinom : ℚ)
  let T : ℚ⟦X⟧ := PowerSeries.mk fun n => (tc n : ℚ)
  let E : ℚ⟦X⟧ := PowerSeries.mk fun n => (ec n : ℚ)
  have hBT : B = 1 + 2 * T := by
    ext n
    have h2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := rfl
    rw [map_add, h2, coeff_C_mul, coeff_mk, coeff_mk, coeff_one]
    cases n with
    | zero => simp
    | succ n => rw [← two_mul_tc_succ]; simp
  have h4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := rfl
  have h2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := rfl
  have hode : (1 - 4 * X) * d⁄dX B = 2 * B := by
    ext n
    rw [sub_mul, one_mul, map_sub, mul_assoc, h4, h2, coeff_C_mul, coeff_C_mul, coeff_derivative]
    cases n with
    | zero => simp [B, Nat.centralBinom]
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, coeff_mk]
      have := congrArg (Nat.cast (R := ℚ)) (Nat.succ_mul_centralBinom_succ (n + 1))
      push_cast at this ⊢
      linarith
  have hB : (1 - 4 * X) * B ^ 2 = 1 := by
    apply PowerSeries.derivative.ext (R := ℚ)
    · have h1 : d⁄dX ((1 - 4 * X) * B ^ 2) = (1 - 4 * X) * (2 * B * d⁄dX B) - 4 * B ^ 2 := by
        rw [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.leibniz, h4]
        simp [PowerSeries.derivative_C]
        ring
      rw [h1, show (1 - 4 * X) * (2 * B * d⁄dX B) = 2 * B * ((1 - 4 * X) * d⁄dX B) by ring,
        hode]
      simp
      ring
    · simp [B]
  have hE : (1 - 4 * X) * E = X := by
    ext n
    rw [sub_mul, one_mul, map_sub, mul_assoc, h4, coeff_C_mul, coeff_X]
    cases n with
    | zero => simp [E, ec]
    | succ n =>
      rw [coeff_succ_X_mul, coeff_mk, coeff_mk]
      cases n with
      | zero => simp [ec]
      | succ n => simp [ec]; ring
  have hne : (1 - 4 * X : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff (R := ℚ)) h
    simp at this
  have hT : T * T + T = E := by
    have h40 : (4 : ℚ⟦X⟧) ≠ 0 := by
      rw [h4]; intro h
      have := congrArg (constantCoeff (R := ℚ)) h
      simp at this
    apply mul_left_cancel₀ hne
    apply mul_left_cancel₀ h40
    rw [hE]
    rw [hBT] at hB
    linear_combination hB
  have := congrArg (coeff (R := ℚ) n) hT
  rw [map_add, coeff_mul, coeff_mk, coeff_mk] at this
  simp only [coeff_mk, T] at this
  exact_mod_cast this

section Fix
variable {A : Type*} [NormedRing A]

def hT (y : A) : A := ∑' n, tc n • y ^ n

def idemFix (a : A) : A := a + (a + a - 1) * hT (a - a * a)

theorem idemFix_eq (a : A) :
    idemFix a = a + (a * hT (a - a * a) + a * hT (a - a * a) - hT (a - a * a)) := by
  simp only [idemFix]; noncomm_ring

theorem norm_tc_term_le (y : A) (n : ℕ) : ‖tc n • y ^ n‖ ≤ (4 * ‖y‖) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    refine (norm_nsmul_le).trans ?_
    rw [mul_pow]
    refine mul_le_mul ?_ (norm_pow_le' y n.succ_pos) (norm_nonneg _) (by positivity)
    exact_mod_cast tc_le (n + 1)

theorem norm_tc_term_succ_le (y : A) (n : ℕ) :
    ‖tc (n + 1) • y ^ (n + 1)‖ ≤ (4 * ‖y‖) ^ n * ‖y‖ := by
  refine (norm_nsmul_le).trans ?_
  calc (tc (n + 1) : ℝ) * ‖y ^ (n + 1)‖ ≤ 4 ^ n * ‖y‖ ^ (n + 1) := by
        refine mul_le_mul ?_ (norm_pow_le' y n.succ_pos) (norm_nonneg _) (by positivity)
        exact_mod_cast tc_succ_le n
    _ = (4 * ‖y‖) ^ n * ‖y‖ := by rw [mul_pow]; ring

theorem summable_norm_tc {y : A} (h : 4 * ‖y‖ < 1) : Summable fun n => ‖tc n • y ^ n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_tc_term_le y)
    (summable_geometric_of_lt_one (by positivity) h)

theorem norm_hT_le {y : A} (h : 4 * ‖y‖ < 1) : ‖hT y‖ ≤ ‖y‖ / (1 - 4 * ‖y‖) := by
  have hs := summable_norm_tc h
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [hs.tsum_eq_zero_add]
  have hg := summable_geometric_of_lt_one (by positivity) h
  simp only [tc_zero, zero_smul, norm_zero, zero_add]
  refine (((summable_nat_add_iff 1).2 hs).tsum_le_tsum (norm_tc_term_succ_le y)
    (hg.mul_right _)).trans ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) h, div_eq_inv_mul]

@[simp] theorem hT_zero : hT (0 : A) = 0 := by
  unfold hT
  rw [← tsum_zero (α := A) (β := ℕ)]
  congr 1
  funext n
  cases n with
  | zero => simp
  | succ n => simp

theorem idemFix_of_idem {a : A} (h : a * a = a) : idemFix a = a := by simp [idemFix, h]

theorem norm_idemFix_sub_le {a : A} (h : 4 * ‖a - a * a‖ < 1) :
    ‖idemFix a - a‖ ≤ (2 * ‖a‖ + 1) * (‖a - a * a‖ / (1 - 4 * ‖a - a * a‖)) := by
  have h1 : idemFix a - a = (a + a) * hT (a - a * a) - hT (a - a * a) := by
    simp only [idemFix]; noncomm_ring
  have h2 := norm_hT_le h
  rw [h1]
  calc _ ≤ ‖a + a‖ * ‖hT (a - a * a)‖ + ‖hT (a - a * a)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_mul_le _ _) _)
    _ ≤ (2 * ‖a‖) * ‖hT (a - a * a)‖ + ‖hT (a - a * a)‖ := by
        gcongr; rw [two_mul]; exact norm_add_le _ _
    _ = (2 * ‖a‖ + 1) * ‖hT (a - a * a)‖ := by ring
    _ ≤ _ := by gcongr

theorem norm_idemFix_sub_le' {a : A} (h : 8 * ‖a - a * a‖ ≤ 1) :
    ‖idemFix a - a‖ ≤ (2 * ‖a‖ + 1) * (2 * ‖a - a * a‖) := by
  refine (norm_idemFix_sub_le (by linarith [norm_nonneg (a - a * a)])).trans ?_
  gcongr
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (a - a * a)]

theorem continuousAt_hT [CompleteSpace A] {y : A} (h : 4 * ‖y‖ < 1) : ContinuousAt (hT (A := A)) y := by
  obtain ⟨r, hr1, hr2⟩ := exists_between (show ‖y‖ < 1 / 4 by linarith)
  have hr0 : 0 ≤ r := (norm_nonneg y).trans hr1.le
  have hc : ContinuousOn (hT (A := A)) (Metric.closedBall 0 r) := by
    refine continuousOn_tsum (u := fun n => (4 * r) ^ n) (fun n => by fun_prop)
      (summable_geometric_of_lt_one (by positivity) (by linarith)) fun n x hx => ?_
    refine (norm_tc_term_le x n).trans (pow_le_pow_left₀ (by positivity) ?_ n)
    have : ‖x‖ ≤ r := by simpa using hx
    linarith
  refine hc.continuousAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_)
    Metric.ball_subset_closedBall)
  simpa using hr1

theorem continuousAt_idemFix [CompleteSpace A] {a : A} (h : 4 * ‖a - a * a‖ < 1) :
    ContinuousAt (idemFix (A := A)) a := by
  have h1 : ContinuousAt (fun a : A => hT (a - a * a)) a :=
    ContinuousAt.comp (f := fun a : A => a - a * a) (continuousAt_hT h) (by fun_prop)
  unfold idemFix
  exact continuousAt_id.add (((continuousAt_id.add continuousAt_id).sub continuousAt_const).mul h1)

theorem continuous_idemFix_comp [CompleteSpace A] {Z : Type*} [TopologicalSpace Z] {f : Z → A}
    (hf : Continuous f) (h : ∀ z, 4 * ‖f z - f z * f z‖ < 1) :
    Continuous fun z => idemFix (f z) :=
  continuous_iff_continuousAt.2 fun z => (continuousAt_idemFix (h z)).comp hf.continuousAt

theorem hT_mul_self_of_summable [CompleteSpace A] {y : A}
    (hs : Summable fun n => ‖tc n • y ^ n‖) (hgeo : Summable fun n : ℕ => (4 • y) ^ n) :
    (1 - 4 • y) * (hT y * hT y + hT y) = y := by
  have hcoef : ∀ n, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (tc x.1 • y ^ x.1) * (tc x.2 • y ^ x.2) =
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, tc x.1 * tc x.2) • y ^ n := by
    intro n
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [smul_mul_smul_comm, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 : hT y * hT y = ∑' n, (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, tc x.1 * tc x.2) • y ^ n := by
    unfold hT
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
    exact tsum_congr hcoef
  have hs1 : Summable fun n => (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, tc x.1 * tc x.2) • y ^ n := by
    have := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs hs).of_norm
    exact this.congr hcoef
  have h2 : hT y * hT y + hT y = ∑' n, ec n • y ^ n := by
    rw [h1, hT, ← hs1.tsum_add hs.of_norm]
    refine tsum_congr fun n => ?_
    rw [← add_smul, tc_conv]
  have h3 : ∑' n, ec n • y ^ n = y * ∑' n : ℕ, (4 • y) ^ n := by
    have hterm : ∀ n, ec (n + 1) • y ^ (n + 1) = y * (4 • y) ^ n := by
      intro n; rw [ec, smul_pow, mul_smul_comm, pow_succ']
    have hs3 : Summable fun n => ec n • y ^ n := by
      rw [← summable_nat_add_iff 1]
      exact (hgeo.mul_left y).congr fun n => (hterm n).symm
    rw [hs3.tsum_eq_zero_add, tsum_congr hterm, hgeo.tsum_mul_left]
    simp [ec]
  rw [h2, h3]
  have h4 : (1 - 4 • y) * (y * ∑' n : ℕ, (4 • y) ^ n) = y * ((1 - 4 • y) * ∑' n : ℕ, (4 • y) ^ n) := by
    noncomm_ring
  rw [h4, hgeo.one_sub_mul_tsum_pow, mul_one]

theorem hT_mul_self [CompleteSpace A] {y : A} (h : 4 * ‖y‖ < 1) :
    (1 - 4 • y) * (hT y * hT y + hT y) = y :=
  hT_mul_self_of_summable (summable_norm_tc h)
    (summable_geometric_of_norm_lt_one ((norm_nsmul_le).trans_lt (by simpa using h)))

theorem commute_hT {a y : A} (h : Commute a y) : Commute a (hT y) :=
  Commute.tsum_right a fun n => (h.pow_right n).smul_right (tc n)

theorem idemFix_mul_self_of_summable [CompleteSpace A] {a : A}
    (hs : Summable fun n => ‖tc n • (a - a * a) ^ n‖)
    (hgeo : Summable fun n : ℕ => (4 • (a - a * a)) ^ n) :
    idemFix a * idemFix a = idemFix a := by
  have hc : Commute a (hT (a - a * a)) :=
    commute_hT ((Commute.refl a).sub_right ((Commute.refl a).mul_right (Commute.refl a)))
  have hk := hT_mul_self_of_summable hs hgeo
  unfold idemFix
  set T := hT (a - a * a) with hTdef
  have hTa : T * a = a * T := hc.eq.symm
  have hTa' : ∀ x, T * (a * x) = a * (T * x) := fun x => by rw [← mul_assoc, hTa, mul_assoc]
  have key : (a + (a + a - 1) * T) * (a + (a + a - 1) * T) - (a + (a + a - 1) * T) =
      (1 - 4 • (a - a * a)) * (T * T + T) - (a - a * a) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hTa, hTa', one_mul,
      smul_sub, smul_mul_assoc]
    noncomm_ring
  rw [hk, sub_self] at key
  exact sub_eq_zero.1 key

theorem idemFix_mul_self [CompleteSpace A] {a : A} (h : 4 * ‖a - a * a‖ < 1) :
    idemFix a * idemFix a = idemFix a :=
  idemFix_mul_self_of_summable (summable_norm_tc h)
    (summable_geometric_of_norm_lt_one ((norm_nsmul_le).trans_lt (by simpa using h)))

section ScaledPowers

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 A]

theorem norm_tc_term_le_scaled_pow (y : A) (n : ℕ) : ‖tc n • y ^ n‖ ≤ ‖((4 : 𝕜) • y) ^ n‖ := by
  calc
    _ = (tc n : ℝ) * ‖y ^ n‖ := by rw [← Nat.cast_smul_eq_nsmul 𝕜, norm_smul, RCLike.norm_natCast]
    _ ≤ (4 : ℝ) ^ n * ‖y ^ n‖ := by
      gcongr
      exact_mod_cast tc_le n
    _ = _ := by rw [smul_pow, norm_smul, norm_pow (4 : 𝕜), RCLike.norm_ofNat]

theorem idemFix_mul_self_of_summable_scaled_pow [CompleteSpace A] {a : A}
    (hs : Summable fun n : ℕ => ‖((4 : 𝕜) • (a - a * a)) ^ n‖) :
    idemFix a * idemFix a = idemFix a := by
  apply idemFix_mul_self_of_summable
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_tc_term_le_scaled_pow (𝕜 := 𝕜) _) hs)
  simpa only [← Nat.cast_ofNat (R := 𝕜) (n := 4), Nat.cast_smul_eq_nsmul] using hs.of_norm

end ScaledPowers

private theorem continuous_tsum_of_tail_le {Z : Type*} [TopologicalSpace Z] [CompleteSpace A]
    (g : ℕ → Z → A) (hg : ∀ n, Continuous (g n)) (k : ℕ)
    {u : ℕ → ℝ} (hu : Summable u) (hle : ∀ n z, ‖g (n + k) z‖ ≤ u n) :
    Continuous fun z => ∑' n, g n z := by
  have ht : Continuous (fun z => ∑' n, g (n + k) z) :=
    continuous_tsum (fun n => hg (n + k)) hu hle
  have hseries (z : Z) : (∑' n, g n z) =
      (∑ n ∈ Finset.range k, g n z) + ∑' n, g (n + k) z := by
    have hs : Summable (fun n : ℕ => ‖g (n + k) z‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hle n z) hu
    have hfull : Summable (fun n : ℕ => ‖g n z‖) :=
      (summable_nat_add_iff (f := fun n : ℕ => ‖g n z‖) k).mp hs
    have hsum : Summable (fun n : ℕ => g n z) := hfull.of_norm
    exact (hsum.sum_add_tsum_nat_add k).symm
  have hprefix : Continuous (fun z => ∑ n ∈ Finset.range k, g n z) :=
    continuous_finsetSum _ (fun n _ => hg n)
  rw [show (fun z => ∑' n, g n z) =
    (fun z => (∑ n ∈ Finset.range k, g n z) + ∑' n, g (n + k) z) from funext hseries]
  exact hprefix.add ht

section ScaledPowers

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 A]

theorem continuous_idemFix_of_norm_scaled_pow_tail_le [CompleteSpace A] {Z : Type*} [TopologicalSpace Z]
    {a : Z → A} (ha : Continuous a) (k : ℕ) {u : ℕ → ℝ} (hu : Summable u)
    (hle : ∀ n z, ‖((4 : 𝕜) • (a z - a z * a z)) ^ (n + k)‖ ≤ u n) :
    Continuous fun z => idemFix (a z) := by
  let y (z : Z) := a z - a z * a z
  let g (n : ℕ) (z : Z) := tc n • y z ^ n
  have hy : Continuous y := ha.sub (ha.mul ha)
  have hg (n : ℕ) : Continuous (g n) := (hy.pow n).const_smul (tc n)
  have htail (n : ℕ) (z : Z) : ‖g (n + k) z‖ ≤ u n :=
    (norm_tc_term_le_scaled_pow (𝕜 := 𝕜) (y z) _).trans (hle n z)
  have hc : Continuous (fun z => hT (y z)) :=
    continuous_tsum_of_tail_le g hg k hu htail
  exact ha.add (((ha.add ha).sub continuous_const).mul hc)

end ScaledPowers

theorem map_hT_of_summable {B : Type*} [NormedRing B] [CompleteSpace A]
    (f : A →ₙ+* B) (hf : Continuous f) {y : A} (hs : Summable fun n => ‖tc n • y ^ n‖) :
    f (hT y) = hT (f y) := by
  have h1 := (hs.of_norm.hasSum.map (f : A →+ B) hf).tsum_eq
  refine h1.symm.trans (tsum_congr fun n => ?_)
  have hp : ∀ n, f (y ^ (n + 1)) = f y ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, map_mul, ih, pow_succ _ (n + 1)]
  cases n with
  | zero => simp
  | succ n => exact (map_nsmul (f : A →+ B) _ _).trans (congrArg _ (hp n))

theorem map_hT {B : Type*} [NormedRing B] [CompleteSpace A] (f : A →ₙ+* B) (hf : Continuous f) {y : A}
    (h : 4 * ‖y‖ < 1) : f (hT y) = hT (f y) :=
  map_hT_of_summable f hf (summable_norm_tc h)

theorem map_idemFix_of_summable {B : Type*} [NormedRing B] [CompleteSpace A]
    (f : A →ₙ+* B) (hf : Continuous f) {a : A} (hs : Summable fun n => ‖tc n • (a - a * a) ^ n‖) :
    f (idemFix a) = idemFix (f a) := by
  rw [idemFix_eq, idemFix_eq]
  simp only [map_add, map_sub, map_mul, map_hT_of_summable f hf hs]

theorem map_idemFix {B : Type*} [NormedRing B] [CompleteSpace A] (f : A →ₙ+* B) (hf : Continuous f)
    {a : A} (h : 4 * ‖a - a * a‖ < 1) : f (idemFix a) = idemFix (f a) :=
  map_idemFix_of_summable f hf (summable_norm_tc h)

theorem norm_defect_le_of_idempotent {p q : A} (hp : p * p = p) :
    ‖q - q * q‖ ≤ ‖q - p‖ * (1 + 2 * ‖p‖ + ‖q - p‖) := by
  let d := q - p
  have h : q - q * q = d - p * d - d * p - d * d := by
    have he : q = p + d := by dsimp [d]; abel
    rw [he]
    simp only [mul_add, add_mul, hp]
    abel
  rw [h]
  calc
    _ ≤ ‖d‖ + ‖p * d‖ + ‖d * p‖ + ‖d * d‖ := by
      exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl))
    _ ≤ ‖d‖ + ‖p‖ * ‖d‖ + ‖d‖ * ‖p‖ + ‖d‖ * ‖d‖ := by
      gcongr <;> exact norm_mul_le _ _
    _ = _ := by change _ = ‖d‖ * (1 + 2 * ‖p‖ + ‖d‖); ring

theorem norm_segment_le [NormedAlgebra ℝ A] {p p' : A} (hp : p * p = p) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : ‖(p + s • (p' - p)) - (p + s • (p' - p)) * (p + s • (p' - p))‖ ≤
      ‖p' - p‖ * (1 + 2 * ‖p‖ + ‖p' - p‖) := by
  set d := p' - p
  have h2 : (p + s • d) - (p + s • d) * (p + s • d) = s • (d - p * d - d * p) - (s * s) • (d * d) := by
    simp only [mul_add, add_mul, hp, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
      smul_add]
    abel
  rw [h2]
  have hs : ‖s‖ ≤ 1 := by rw [Real.norm_of_nonneg h0]; exact h1
  have hss : ‖s * s‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_mul hs hs (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc _ ≤ ‖s • (d - p * d - d * p)‖ + ‖(s * s) • (d * d)‖ := norm_sub_le _ _
    _ ≤ 1 * (‖d‖ + ‖p‖ * ‖d‖ + ‖d‖ * ‖p‖) + 1 * (‖d‖ * ‖d‖) := by
        refine add_le_add ((norm_smul_le _ _).trans ?_) ((norm_smul_le _ _).trans ?_)
        · refine mul_le_mul hs ?_ (norm_nonneg _) zero_le_one
          refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) (norm_mul_le _ _))
          exact add_le_add_right (norm_mul_le _ _) _
        · exact mul_le_mul hss (norm_mul_le _ _) (norm_nonneg _) zero_le_one
    _ = _ := by ring

end Fix

section MatrixFix
open scoped Matrix.Norms.Operator
variable {R S : Type*} [NormedRing R] [CompleteSpace R] [NormedRing S] [CompleteSpace S]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem continuous_idemFix_matrix {Z : Type*} [TopologicalSpace Z] {f : Z → Matrix ι ι R}
    (hf : Continuous f) (h : ∀ z, 4 * ‖f z - f z * f z‖ < 1) :
    Continuous fun z => idemFix (f z) :=
  continuous_idemFix_comp (A := Matrix ι ι R) hf h

theorem idemFix_reindex (e : ι ≃ κ) {a : Matrix ι ι R} (h : 4 * ‖a - a * a‖ < 1) :
    idemFix (Matrix.reindex e e a) = Matrix.reindex e e (idemFix a) :=
  (map_idemFix (Matrix.reindexRingEquiv R e : Matrix ι ι R →+* Matrix κ κ R).toNonUnitalRingHom
    ((continuous_id (X := Matrix ι ι R)).matrix_reindex e e) h).symm

omit [CompleteSpace S] in
theorem idemFix_map (f : R →+* S) (hf : Continuous f) {a : Matrix ι ι R} (h : 4 * ‖a - a * a‖ < 1) :
    idemFix (a.map f) = (idemFix a).map f :=
  (map_idemFix (f.mapMatrix : Matrix ι ι R →+* Matrix ι ι S).toNonUnitalRingHom
    ((continuous_id (X := Matrix ι ι R)).matrix_map hf) h).symm

def blockHom (R ι κ : Type*) [NormedRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Matrix ι ι R × Matrix κ κ R →+* Matrix (ι ⊕ κ) (ι ⊕ κ) R where
  toFun x := Matrix.fromBlocks x.1 0 0 x.2
  map_one' := Matrix.fromBlocks_one
  map_zero' := Matrix.fromBlocks_zero
  map_mul' x y := by simp [Matrix.fromBlocks_multiply]
  map_add' x y := by simp [Matrix.fromBlocks_add]

theorem idemFix_fromBlocks {a : Matrix ι ι R} {b : Matrix κ κ R} (ha : 4 * ‖a - a * a‖ < 1)
    (hb : 4 * ‖b - b * b‖ < 1) : idemFix (Matrix.fromBlocks a 0 0 b) =
      Matrix.fromBlocks (idemFix a) 0 0 (idemFix b) := by
  have h : 4 * ‖(a, b) - (a, b) * (a, b)‖ < 1 := by
    rw [Prod.mk_mul_mk, Prod.mk_sub_mk, Prod.norm_def]
    rcases le_total ‖a - a * a‖ ‖b - b * b‖ with h | h
    · simpa [max_eq_right h] using hb
    · simpa [max_eq_left h] using ha
  have h1 := map_idemFix (RingHom.fst (Matrix ι ι R) (Matrix κ κ R)).toNonUnitalRingHom
    continuous_fst h
  have h2 := map_idemFix (RingHom.snd (Matrix ι ι R) (Matrix κ κ R)).toNonUnitalRingHom
    continuous_snd h
  have hc : Continuous (blockHom R ι κ) :=
    Continuous.matrix_fromBlocks (A := fun x : Matrix ι ι R × Matrix κ κ R => x.1) continuous_fst
      continuous_const continuous_const continuous_snd
  have h3 := map_idemFix (blockHom R ι κ).toNonUnitalRingHom hc h
  refine h3.symm.trans ?_
  change Matrix.fromBlocks (idemFix (a, b)).1 0 0 (idemFix (a, b)).2 = _
  exact congrArg₂ (fun x y => Matrix.fromBlocks x 0 0 y) h1 h2

end MatrixFix

section Ctrl
variable {G : Type*} [Group G] {X : Type*} [MulAction G X] {R : Type*} [NormedRing R]
variable {ι : Type*}

theorem isClosed_ctrl (l : ι → X) : IsClosed {A : Matrix ι ι (Ell1 G R) | Ctrl l A} := by
  have : {A : Matrix ι ι (Ell1 G R) | Ctrl l A} =
      ⋂ (i) (j) (g) (_ : ¬ l i = g • l j), {A | A i j g = 0} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Ctrl]
    exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun g => not_imp_comm
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun g =>
    isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  exact (Ell1.continuous_eval g).comp (continuous_id.matrix_elem i j)

theorem Ctrl.sum {ν : Type*} (s : Finset ν) {l : ι → X} {f : ν → Matrix ι ι (Ell1 G R)}
    (h : ∀ n ∈ s, Ctrl l (f n)) : Ctrl l (∑ n ∈ s, f n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ctrl.zero l
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun n hn => h n (Finset.mem_insert_of_mem hn))

theorem Ctrl.tsum {ν : Type*} {l : ι → X} {f : ν → Matrix ι ι (Ell1 G R)}
    (h : ∀ n, Ctrl l (f n)) : Ctrl l (∑' n, f n) := by
  by_cases hs : Summable f
  · exact (isClosed_ctrl l).mem_of_tendsto hs.hasSum
      (Filter.Eventually.of_forall fun s => Ctrl.sum s fun n _ => h n)
  · rw [tsum_eq_zero_of_not_summable hs]; exact Ctrl.zero l

theorem Ctrl.smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] (c : 𝕜) {l : ι → X}
    {A : Matrix ι ι (Ell1 G R)} (hA : Ctrl l A) : Ctrl l (c • A) := by
  intro i j g h
  refine hA i j g fun h2 => h ?_
  rw [Matrix.smul_apply, Ell1.smul_apply, h2, smul_zero]

variable [CompleteSpace R]

theorem Ctrl.mul [Fintype ι] {l : ι → X} {A B : Matrix ι ι (Ell1 G R)} (hA : Ctrl l A)
    (hB : Ctrl l B) : Ctrl l (A * B) := by
  intro i j g h
  rw [Matrix.mul_apply, Ell1.coe_sum] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Ell1.mul_apply] at hk
  have : ∃ a, A i k a * B k j (a⁻¹ * g) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hk (by simp [hcon])
  obtain ⟨a, ha⟩ := this
  rw [hA i k a (left_ne_zero_of_mul ha), hB k j _ (right_ne_zero_of_mul ha), smul_smul,
    mul_inv_cancel_left]

variable [Fintype ι] [DecidableEq ι]

theorem Ctrl.pow {l : ι → X} {A : Matrix ι ι (Ell1 G R)} (hA : Ctrl l A) (n : ℕ) :
    Ctrl l (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Ctrl.one l
  | succ n ih => rw [pow_succ]; exact ih.mul hA

def ctrlSubalgebra (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra 𝕜 R] (l : ι → X) :
    Subalgebra 𝕜 (Matrix ι ι (Ell1 G R)) where
  carrier := {A | Ctrl l A}
  mul_mem' h h' := Ctrl.mul h h'
  add_mem' h h' := Ctrl.add h h'
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]; exact (Ctrl.one l).smul c

theorem mem_ctrlSubalgebra {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] {l : ι → X}
    {A : Matrix ι ι (Ell1 G R)} : A ∈ ctrlSubalgebra 𝕜 l ↔ Ctrl l A := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
theorem Ctrl.nsmul {l : ι → X} {A : Matrix ι ι (Ell1 G R)} (hA : Ctrl l A) (n : ℕ) :
    Ctrl l (n • A) := by
  induction n with
  | zero => rw [zero_smul]; exact Ctrl.zero l
  | succ n ih => rw [succ_nsmul]; exact ih.add hA

open scoped Matrix.Norms.Operator in
theorem Ctrl.hT {l : ι → X} {A : Matrix ι ι (Ell1 G R)} (hA : Ctrl l A) : Ctrl l (Bost.hT A) :=
  Ctrl.tsum fun n => (hA.pow n).nsmul _

open scoped Matrix.Norms.Operator in
theorem Ctrl.idemFix {l : ι → X} {A : Matrix ι ι (Ell1 G R)} (hA : Ctrl l A) :
    Ctrl l (Bost.idemFix A) :=
  hA.add (((hA.add hA).sub (Ctrl.one l)).mul (hA.sub (hA.mul hA)).hT)

end Ctrl

end Bost
