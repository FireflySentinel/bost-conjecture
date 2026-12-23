module

public import Bost.An.Rows.Time
public import Bost.An.Scalar.Uniform

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory Filter
namespace Bost.An.Rows
open Kernel

variable (H : Type*) [Group H]

def geom : ℝ := (weighted_entry (H:=H)).choose

theorem geom_one : 1 ≤ geom H := (weighted_entry (H:=H)).choose_spec.1

def area : ℝ := density_integral.choose

theorem area_one : 1 ≤ area := density_integral.choose_spec.1

def base : ℝ := 256 * geom H

theorem base_one : 1 ≤ base H :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (geom_one H)

def cap (M : ℝ) : ℝ := base H * max 1 M

theorem cap_one (M : ℝ) : 1 ≤ cap H M :=
  one_le_mul_of_one_le_of_one_le (base_one H) (le_max_left _ _)

def ratio (M : ℝ) : ℝ := 2 * area * cap H M

theorem ratio_one (M : ℝ) : 1 ≤ ratio H M :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) area_one)
    (cap_one H M)

def factor (n ζ : ℝ) (m : ℕ) : ℝ := (base H)^(m+1) * (ζ * Lk n m)^m

theorem factor_nonneg {n ζ : ℝ} (hn : 0 ≤ n) (hz : 0 < ζ) (m : ℕ) :
    0 ≤ factor H n ζ m :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (base_one H)) _)
    (pow_nonneg (mul_nonneg hz.le (Lk_nonneg hn _)) _)

variable {H} {L : WordLen H} {a M n ρ ζ D : ℝ} {m : ℕ} {A : H → ℝ≥0∞}

def major (L : WordLen H) (a : ℝ) (A : H → ℝ≥0∞) (n ρ ζ : ℝ)
    (g : Fin (m+1) → H) (t : Fin m → ℝ) : ℝ≥0∞ :=
  charge L a A g * ENNReal.ofReal (factor H n ζ m) * ENNReal.ofReal (density n ρ t)

def mass (f : (Fin (m+1) → H) → Finset ℤ → (Fin m → ℝ) → ℝ≥0∞) :=
  ∑' g, ∑ J ∈ choices m, ∫⁻ t in simplex m, f g J t

omit [Group H] in
theorem mass_mono {f f' : (Fin (m+1) → H) → Finset ℤ → (Fin m → ℝ) → ℝ≥0∞}
    (h : ∀ g, ∀ J ∈ choices m, ∀ t ∈ simplex m, f g J t ≤ f' g J t) :
    mass f ≤ mass f' := by
  refine ENNReal.tsum_le_tsum fun g => Finset.sum_le_sum fun J hJ =>
    lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurable_simplex m)] with t ht using h g J hJ t ht

omit [Group H] in
theorem mass_mul (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : (Fin (m+1) → H) → Finset ℤ → (Fin m → ℝ) → ℝ≥0∞) :
    mass (fun g J t => c * f g J t) = c * mass f := by
  simp only [mass,lintegral_const_mul' _ _ hc,← Finset.mul_sum,ENNReal.tsum_mul_left]

omit [Group H] in
theorem mass_add (f f' : (Fin (m+1) → H) → Finset ℤ → (Fin m → ℝ) → ℝ≥0∞)
    (h : ∀ g J, Measurable (f g J)) :
    mass (fun g J t => f g J t + f' g J t) = mass f + mass f' := by
  simp only [mass,lintegral_add_left (h _ _),Finset.sum_add_distrib,ENNReal.tsum_add]

theorem rate_eq (H : Type*) [Group H] (M n ζ : ℝ) (m : ℕ) :
    (max 1 M)^(m+1) * (2:ℝ)^m * factor H n ζ m * timeFactor area n m =
      cap H M * rowTerm (ratio H M) ζ n m := by
  unfold rowTerm ratio cap factor timeFactor
  simp only [mul_pow,pow_succ]
  ring

theorem rate_nonneg {K : ℝ} (hK : 1 ≤ K) (hn : 0 ≤ n) (hz : 0 < ζ) (m : ℕ) :
    0 ≤ rowTerm K ζ n m := by
  have h : 0 ≤ K := zero_le_one.trans hK
  have := Lk_nonneg hn m
  unfold rowTerm
  positivity

theorem major_mass (h : Moment L a M A)
    (hr : 1 ≤ ρ) (hrn : ρ ≤ n) (hz : 0 < ζ) (m : ℕ) :
    mass (m:=m) (fun g _ t => major L a A n ρ ζ g t) ≤
      ENNReal.ofReal (cap H M * rowTerm (ratio H M) ζ n m) := by
  have hn := hr.trans hrn
  have hi := density_integral.choose_spec.2 n ρ m hr hrn
  have hA : Moment L a (max 1 M) A := h.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hq : (choices m).card ≤ (2:ℝ≥0∞)^m := by exact_mod_cast choices_card m
  have hb := factor_nonneg H (zero_le_one.trans hn) hz m
  have hu : 0 ≤ max 1 M := zero_le_one.trans (le_max_left _ _)
  rw [← rate_eq,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hu,ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]
  calc
    _ = (∑' g : Fin (m+1) → H, charge L a A g) * ((choices m).card:ℝ≥0∞) *
        ENNReal.ofReal (factor H n ζ m) * ∫⁻ t in simplex m, ENNReal.ofReal (density n ρ t) := by
      simp only [mass,major,lintegral_const_mul _ (continuous_density n ρ m).measurable.ennreal_ofReal,
        Finset.sum_const,nsmul_eq_mul,← ENNReal.tsum_mul_right]
      refine tsum_congr fun g => ?_
      ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' (charge_sum hA _) hq) le_rfl) hi

end Bost.An.Rows
