module

public import Bost.LieQuotient.Gleason.Conv

@[expose] public section

open Set Filter Topology MeasureTheory Pointwise

namespace Bost.LieQuotient.Gleason.Bootstrap

variable {G : Type*} [Group G]

theorem dlt_mul_apply (f : G → ℝ) (a b x : G) :
    dlt (a * b) f x = dlt a f x + dlt b f (a⁻¹ * x) := by
  simp only [dlt, mul_inv_rev, mul_assoc]
  ring

theorem abs_dlt_list_prod_le (f : G → ℝ) (c : G → ℝ) (l : List G)
    (hc : ∀ g ∈ l, ∀ x, |dlt g f x| ≤ c g) (x : G) : |dlt l.prod f x| ≤ (l.map c).sum := by
  induction l generalizing x with
  | nil => simp [dlt]
  | cons g l ih =>
    rw [List.prod_cons, dlt_mul_apply, List.map_cons, List.sum_cons]
    have h1 := hc g List.mem_cons_self x
    have h2 := ih (fun g' hg' => hc g' (List.mem_cons_of_mem g hg')) (g⁻¹ * x)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem abs_dlt_pow_sub_le (f : G → ℝ) (g : G) (n : ℕ) {δ : ℝ}
    (h : ∀ i < n, ∀ x, |dlt (g ^ i) (dlt g f) x| ≤ δ) (x : G) :
    |dlt (g ^ n) f x - n * dlt g f x| ≤ n * δ := by
  induction n with
  | zero => simp [dlt]
  | succ n ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n) x
    have e : dlt (g ^ (n + 1)) f x - ((n + 1 : ℕ) : ℝ) * dlt g f x =
        (dlt (g ^ n) f x - n * dlt g f x) - dlt (g ^ n) (dlt g f) x := by
      rw [pow_succ, dlt_mul_apply]
      simp only [dlt]
      push_cast
      ring
    rw [e]
    push_cast
    calc _ ≤ |dlt (g ^ n) f x - n * dlt g f x| + |dlt (g ^ n) (dlt g f) x| := abs_sub _ _
      _ ≤ n * δ + δ := add_le_add h1 h2
      _ = (n + 1) * δ := by ring

theorem abs_sub_pow_le (f : G → ℝ) (g : G) {c : ℝ} (h : ∀ x, |dlt g f x| ≤ c) (n : ℕ) :
    |f (g ^ n) - f 1| ≤ n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : f (g ^ (n + 1)) - f 1 = dlt g f (g ^ (n + 1)) + (f (g ^ n) - f 1) := by
      simp only [dlt, pow_succ', inv_mul_cancel_left]
      ring
    rw [e]
    push_cast
    calc _ ≤ |dlt g f (g ^ (n + 1))| + |f (g ^ n) - f 1| := abs_add_le _ _
      _ ≤ c + n * c := add_le_add (h _) ih
      _ = (n + 1) * c := by ring

theorem conv_eq_zero_of_notMem [MeasurableSpace G] (μ : Measure G) {ψ η : G → ℝ} {P Q : Set G}
    (hψ : ∀ y, ψ y ≠ 0 → y ∈ P) (hη : ∀ z, η z ≠ 0 → z ∈ Q) {x : G} (hx : x ∉ P * Q) :
    conv μ ψ η x = 0 := by
  have e : (fun y => ψ y * η (y⁻¹ * x)) = fun _ => 0 := by
    funext y
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
    exact hx ⟨y, hψ y h1, y⁻¹ * x, hη _ h2, mul_inv_cancel_left y x⟩
  simp only [conv, e, integral_zero]

theorem abs_conv_le [MeasurableSpace G] (μ : Measure G) {ψ η : G → ℝ} {S : Set G}
    (hS : MeasurableSet S) (hμS : μ S < ⊤) (hψ1 : ∀ y, |ψ y| ≤ 1) (hη1 : ∀ z, |η z| ≤ 1)
    (hψS : ∀ y ∉ S, ψ y = 0) (x : G) : |conv μ ψ η x| ≤ μ.real S := by
  have := abs_integral_le_of_support μ (fun y => ψ y * η (y⁻¹ * x)) hS hμS (c := 1)
    (fun y _ => by
      rw [abs_mul]
      exact (mul_le_mul (hψ1 y) (hη1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    (fun y hy => by simp [hψS y hy])
  simpa [conv] using this

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

theorem abs_dlt_dlt_conv_le {ψ η : G → ℝ} (hψ : IsBump ψ) (hη : IsBdd η) (h k : G) {S : Set G}
    (hS : MeasurableSet S) (hμS : μ S < ⊤) {a b : ℝ} (hS0 : ∀ y ∉ S, dlt h ψ y = 0)
    (ha : ∀ y ∈ S, |dlt h ψ y| ≤ a) (hb : ∀ y ∈ S, ∀ z, |dlt (y⁻¹ * k * y) η z| ≤ b) (x : G) :
    |dlt k (dlt h (conv μ ψ η)) x| ≤ a * b * μ.real S := by
  rw [dlt_conv μ hψ hη h, dlt_conv_eq_integral μ (hψ.dlt h) hη k x]
  refine abs_integral_le_of_support μ _ hS hμS (fun y hy => ?_) (fun y hy => by simp [hS0 y hy])
  rw [abs_mul]
  exact mul_le_mul (ha y hy) (hb y hy _) (abs_nonneg _) ((abs_nonneg _).trans (ha y hy))

theorem measureReal_le_conv_one {ψ η : G → ℝ} (hψ : IsBump ψ) (hη : IsBdd η) {U : Set G}
    (hU : MeasurableSet U) (hψ0 : ∀ y, 0 ≤ ψ y) (hη0 : ∀ z, 0 ≤ η z)
    (hψU : ∀ y ∈ U, ψ y = 1) (hηU : ∀ y ∈ U, η y⁻¹ = 1) : μ.real U ≤ conv μ ψ η 1 := by
  have hi := integrable_conv μ hψ hη 1
  have h1 : ∫ y in U, ψ y * η (y⁻¹ * 1) ∂μ = ∫ _ in U, (1 : ℝ) ∂μ :=
    setIntegral_congr_fun hU fun y hy => by simp [hψU y hy, hηU y hy]
  have h2 := setIntegral_le_integral (s := U) hi
    (Eventually.of_forall fun y => mul_nonneg (hψ0 y) (hη0 _))
  rw [h1, setIntegral_const, smul_eq_mul, mul_one] at h2
  exact h2

end Bost.LieQuotient.Gleason.Bootstrap
