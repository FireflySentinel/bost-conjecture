import Bost.An.Rows.Alphabet

/-! # The ordered time simplex and its density -/

noncomputable section
open scoped ENNReal
open MeasureTheory Filter
namespace Bost.An.Rows
open Kernel

variable {m : ℕ} {n ρ : ℝ}

def simplex (m : ℕ) := {t : Fin m → ℝ | Monotone t ∧ ∀ i, t i ∈ Set.Icc (0:ℝ) 9}

theorem compact_simplex (m : ℕ) : IsCompact (simplex m) := by
  have he : simplex m = {t | Monotone t} ∩
      Set.Icc (fun _ : Fin m => (0:ℝ)) (fun _ => (9:ℝ)) := by
    ext t
    simp [simplex,Set.mem_Icc,Pi.le_def,forall_and]
  rw [he]
  exact isCompact_Icc.inter_left isClosed_monotone

theorem measurable_simplex (m : ℕ) : MeasurableSet (simplex m) :=
  (compact_simplex m).measurableSet

def density (n ρ : ℝ) (t : Fin m → ℝ) : ℝ :=
  ∏ i, (1 + (∑ j, vth (n * |t i - t j| / ρ)) / ρ) ^ (1/4 : ℝ)

theorem NN_eq {v : ℤ → ℝ} {t : Fin m → ℝ} (ht : ∀ i, v (pos i) = t i) :
    NN n ρ v (future m) = density n ρ t := by
  simp only [NN,nbr,future_prod,future_sum,ht,density]

theorem density_one (hr : 1 ≤ ρ) (t : Fin m → ℝ) : 1 ≤ density n ρ t := by
  apply Finset.one_le_prod₀
  intro i hi
  refine Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg ?_ (by linarith))) (by norm_num)
  exact Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem continuous_density (n ρ : ℝ) (m : ℕ) :
    Continuous (density (m:=m) n ρ) := by
  refine continuous_finsetProd _ fun i _ =>
    Continuous.rpow_const ?_ (fun _ => Or.inr (by norm_num))
  unfold vth
  fun_prop

def timeFactor (C n : ℝ) (m : ℕ) := C^m / m.factorial * (1 + m / n)^((m:ℝ)/4)

theorem timeFactor_nonneg {C : ℝ} (hc : 1 ≤ C) (hn : 1 ≤ n) (m : ℕ) :
    0 ≤ timeFactor C n m := by
  have : 0 < C := by linarith
  have : 0 < n := by linarith
  unfold timeFactor
  positivity

theorem density_integral : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n ρ : ℝ) (m : ℕ), 1 ≤ ρ → ρ ≤ n →
    ∫⁻ t in simplex m, ENNReal.ofReal (density n ρ t) ≤ ENNReal.ofReal (timeFactor C n m) := by
  obtain ⟨C,hC,h⟩ := integral_NN
  refine ⟨C,hC,fun n ρ m hr hrn => ?_⟩
  have hi : IntegrableOn (density n ρ) (simplex m) volume := (continuous_density n ρ m).continuousOn.integrableOn_compact (compact_simplex m)
  have hnn : 0 ≤ᵐ[volume.restrict (simplex m)] density n ρ :=
    Eventually.of_forall fun t => zero_le_one.trans (density_one hr t)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
  exact ENNReal.ofReal_le_ofReal (h n ρ m hr hrn)

def choices (m : ℕ) : Finset (Finset ℤ) := (Finset.Ioo (0:ℤ) m).powerset

@[simp] theorem mem_choices {J : Finset ℤ} : J ∈ choices m ↔ J ⊆ Finset.Ioo 0 (m:ℤ) :=
  Finset.mem_powerset

theorem choices_card (m : ℕ) : (choices m).card ≤ 2^m := by
  rw [choices,Finset.card_powerset,Int.card_Ioo]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Bost.An.Rows
