module

public import Bost.Amenable.HermiteBasis
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

noncomputable section
open MeasureTheory

namespace Bost.Amenable

theorem mul_hermFun (n : ℕ) (t : ℝ) :
    t * hermFun n t = √(((n : ℝ) + 1) / 2) * hermFun (n + 1) t + √((n : ℝ) / 2) * hermFun (n - 1) t := by
  rcases n with _ | k
  · rw [mul_hermFun_zero]; simp
  · rw [mul_hermFun_succ]
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    ring_nf

theorem hasDerivAt_hermFun (n : ℕ) (t : ℝ) :
    HasDerivAt (hermFun n)
      (√((n : ℝ) / 2) * hermFun (n - 1) t - √(((n : ℝ) + 1) / 2) * hermFun (n + 1) t) t := by
  rcases n with _ | k
  · convert hasDerivAt_hermFun_zero t using 1; simp
  · convert hasDerivAt_hermFun_succ k t using 1
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    ring_nf

variable {d : ℕ}

abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

def up (j : Fin d) (α : Fin d → ℕ) : Fin d → ℕ := Function.update α j (α j + 1)

def dn (j : Fin d) (α : Fin d → ℕ) : Fin d → ℕ := Function.update α j (α j - 1)

theorem up_injective (j : Fin d) : Function.Injective (up j) := by
  intro α β h
  funext i
  have := congrFun h i
  by_cases hi : i = j
  · subst hi; simpa [up] using this
  · simpa [up, Function.update_of_ne hi] using this

theorem up_apply_self (j : Fin d) (α : Fin d → ℕ) : up j α j = α j + 1 := by simp [up]

theorem dn_up (j : Fin d) (α : Fin d → ℕ) : dn j (up j α) = α := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [up, dn]
  · simp [up, dn, Function.update_of_ne hi]

theorem up_dn {j : Fin d} {α : Fin d → ℕ} (h : α j ≠ 0) : up j (dn j α) = α := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [up, dn]; omega
  · simp [up, dn, Function.update_of_ne hi]

theorem dn_of_zero {j : Fin d} {α : Fin d → ℕ} (h : α j = 0) : dn j α = α := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [dn, h]
  · simp [dn, Function.update_of_ne hi]

theorem coord_mul_hermD (α : Fin d → ℕ) (j : Fin d) (x : Eu d) :
    x j * hermD α x = √(((α j : ℝ) + 1) / 2) * hermD (up j α) x +
      √((α j : ℝ) / 2) * hermD (dn j α) x := by
  rw [hermD_split α j x, up, dn, hermD_update, hermD_update, ← mul_assoc, mul_hermFun]
  ring

theorem hermD_add_single (α : Fin d → ℕ) (j : Fin d) (x : Eu d) (t : ℝ) :
    hermD α (x + t • EuclideanSpace.single j 1) =
      hermFun (α j) (x j + t) * ∏ i ∈ Finset.univ.erase j, hermFun (α i) (x i) := by
  rw [hermD_split α j]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i hi => ?_
    have : i ≠ j := Finset.ne_of_mem_erase hi
    simp [this]

theorem hasLineDerivAt_hermD (α : Fin d → ℕ) (j : Fin d) (x : Eu d) :
    HasLineDerivAt ℝ (hermD α)
      (√((α j : ℝ) / 2) * hermD (dn j α) x - √(((α j : ℝ) + 1) / 2) * hermD (up j α) x) x
      (EuclideanSpace.single j 1) := by
  unfold HasLineDerivAt
  have hc : HasDerivAt (fun t : ℝ => x j + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x j)
  have h := ((hasDerivAt_hermFun (α j) (x j + 0)).comp (0 : ℝ) hc).mul_const
    (∏ i ∈ Finset.univ.erase j, hermFun (α i) (x i))
  simp only [add_zero, mul_one] at h
  convert h using 1
  · funext t
    rw [hermD_add_single]
    rfl
  · rw [dn, up, hermD_update, hermD_update]
    ring

theorem continuous_coord (j : Fin d) : Continuous fun x : Eu d => x j :=
  (EuclideanSpace.proj j).continuous

theorem continuous_hermDC (α : Fin d → ℕ) : Continuous fun x : Eu d => (hermD α x : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_hermD α)

theorem memLp_coord_mul_hermD (α : Fin d → ℕ) (j : Fin d) :
    MemLp (fun x : Eu d => ((x j * hermD α x : ℝ) : ℂ)) 2 := by
  have h := ((memLp_hermD (up j α)).const_mul (√(((α j : ℝ) + 1) / 2) : ℂ)).add
    ((memLp_hermD (dn j α)).const_mul (√((α j : ℝ) / 2) : ℂ))
  refine h.congr_norm (Complex.continuous_ofReal.comp ((continuous_coord j).mul
    (continuous_hermD α))).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [coord_mul_hermD]
  simp

theorem memLp_norm_mul_hermD (α : Fin d → ℕ) :
    MemLp (fun x : Eu d => ((‖x‖ * hermD α x : ℝ) : ℂ)) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.comp (continuous_norm.mul
    (continuous_hermD α))).aestronglyMeasurable).2 ?_
  have h : Integrable (fun x : Eu d => ∑ j, ‖((x j * hermD α x : ℝ) : ℂ)‖ ^ 2) :=
    integrable_finsetSum _ fun j _ =>
      (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.comp ((continuous_coord j).mul
        (continuous_hermD α))).aestronglyMeasurable).1 (memLp_coord_mul_hermD α j)
  refine h.congr (ae_of_all _ fun x => ?_)
  show _ = ‖((‖x‖ * hermD α x : ℝ) : ℂ)‖ ^ 2
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]

def Gm (g : Eu d → ℂ) (α β : Fin d → ℕ) : ℂ := ∫ x, (hermD α x : ℂ) * g x * hermD β x

theorem integrable_herm_mul_herm (α β : Fin d → ℕ) :
    Integrable (fun x : Eu d => ‖(hermD α x : ℂ)‖ * ‖(hermD β x : ℂ)‖) := by
  have := (memLp_hermD α).norm.integrable_mul (memLp_hermD β).norm
  exact this.congr (ae_of_all _ fun x => rfl)

theorem integrable_herm_norm_mul_herm (α β : Fin d → ℕ) :
    Integrable (fun x : Eu d => ‖(hermD α x : ℂ)‖ * ‖((‖x‖ * hermD β x : ℝ) : ℂ)‖) := by
  have := (memLp_hermD α).norm.integrable_mul (memLp_norm_mul_hermD β).norm
  exact this.congr (ae_of_all _ fun x => rfl)

theorem integrable_G {g : Eu d → ℂ} (hg : Continuous g) {C : ℝ}
    (hgb : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖)) (α β : Fin d → ℕ) :
    Integrable (fun x : Eu d => (hermD α x : ℂ) * g x * hermD β x) := by
  refine ((integrable_herm_mul_herm α β).add (integrable_herm_norm_mul_herm α β)).const_mul C
    |>.mono' (((continuous_hermDC α).mul hg).mul (continuous_hermDC β)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
  have hC : 0 ≤ C := le_trans (norm_nonneg _) ((hgb 0).trans (by simp))
  rw [norm_mul, norm_mul, mul_comm ‖(hermD α x : ℂ)‖, mul_assoc]
  calc ‖g x‖ * (‖(hermD α x : ℂ)‖ * ‖(hermD β x : ℂ)‖)
      ≤ C * (1 + ‖x‖) * (‖(hermD α x : ℂ)‖ * ‖(hermD β x : ℂ)‖) :=
        mul_le_mul_of_nonneg_right (hgb x) (by positivity)
    _ = C * (‖(hermD α x : ℂ)‖ * ‖(hermD β x : ℂ)‖ +
          ‖(hermD α x : ℂ)‖ * ‖((‖x‖ * hermD β x : ℝ) : ℂ)‖) := by
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_norm]; ring

end Bost.Amenable
