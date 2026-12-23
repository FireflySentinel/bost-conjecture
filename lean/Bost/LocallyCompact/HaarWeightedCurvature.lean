module

public import Bost.LocallyCompact.CosetDyadicCurvature
public import Bost.LocallyCompact.HaarCoefficientBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace Bost.LocallyCompact.HaarWords

theorem exists_large_dyadicCurvatureScale (A B K : ℝ) {ζ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hζ : 0 < ζ) :
    ∃ L₀ > (0:ℝ), ∀ L ≥ L₀, ∀ᶠ n : ℕ in atTop,
      Real.sqrt (A*(n:ℝ)*Real.sqrt n/Real.sqrt L+B*(n:ℝ)^(9/8:ℝ))*Real.sqrt K ≤ ζ*(n:ℝ)^(3/4:ℝ) := by
  let e := ζ^2/(2*(K+1))
  have he : 0 < e := by dsimp only [e]; positivity
  let L₀ := (1+A/e)^2
  have hL₀ : 0 < L₀ := by dsimp only [L₀]; positivity
  refine ⟨L₀,hL₀,fun L hL => ?_⟩
  have hscale : A/Real.sqrt L ≤ e := by
    have hroot := Real.sqrt_le_sqrt hL
    have hs : Real.sqrt L₀ = 1+A/e := Real.sqrt_sq (by positivity)
    rw [hs] at hroot
    have hLpos : 0 < Real.sqrt L := Real.sqrt_pos.2 (hL₀.trans_le hL)
    apply (div_le_iff₀ hLpos).mpr
    have hh := mul_le_mul_of_nonneg_left hroot he.le
    have hh' : e*(1+A/e) = e+A := by field_simp [he.ne']
    rw [hh'] at hh
    linarith
  have hterminal := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/8)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (B/e))
  filter_upwards [hterminal,eventually_ge_atTop 1] with n hBn hn
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  let X := A*(n:ℝ)*Real.sqrt n/Real.sqrt L+B*(n:ℝ)^(9/8:ℝ)
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hB₀ : B ≤ e*(n:ℝ)^(3/8:ℝ) := by
    have h : B ≤ (n:ℝ)^(3/8:ℝ) * e := (div_le_iff₀ he).mp hBn
    rw [mul_comm]
    exact h
  have hpow₁ : (n:ℝ)*(Real.sqrt n) = (n:ℝ)^(3/2:ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hn₀]
    norm_num
  have hpow₂ : (n:ℝ)^(3/8:ℝ)*(n:ℝ)^(9/8:ℝ) = (n:ℝ)^(3/2:ℝ) := by
    rw [← Real.rpow_add hn₀]
    norm_num
  have hx : X ≤ (2*e)*(n:ℝ)^(3/2:ℝ) := by
    calc
      _ = A/Real.sqrt L*((n:ℝ)*Real.sqrt n)+B*(n:ℝ)^(9/8:ℝ) := by dsimp only [X]; ring
      _ ≤ e*((n:ℝ)*Real.sqrt n)+(e*(n:ℝ)^(3/8:ℝ))*(n:ℝ)^(9/8:ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hscale (by positivity))
          (mul_le_mul_of_nonneg_right hB₀ (Real.rpow_nonneg hn₀.le _))
      _ = _ := by rw [hpow₁,mul_assoc e,hpow₂]; ring
  have hcoef : 2*e*K ≤ ζ^2 := by
    have ht : (K+1) ≠ 0 := by positivity
    have heq : 2*e*(K+1) = ζ^2 := by dsimp only [e]; field_simp [ht]
    linarith
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hX,Real.sq_sqrt hK,mul_pow,← Real.rpow_natCast ((n:ℝ)^(3/4:ℝ)) 2,
    ← Real.rpow_mul hn₀.le]
  norm_num
  exact (mul_le_mul_of_nonneg_right hx hK).trans (by
    rw [mul_right_comm (2*e)]
    exact mul_le_mul_of_nonneg_right hcoef (by positivity))

theorem curvatureBound_le_haarExteriorWeight {n ζ c K : ℝ} (hn : 0 < n) (hζ : 0 ≤ ζ)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hsmall : c*Real.sqrt K ≤ ζ*n^(3/4:ℝ))
    (d : ℤ → ℝ) (hd : ∀ i, 0 ≤ d i) {I : Finset ℤ} {m : ℕ} (hI : I.card = 2*m) :
    ((I.card:ℝ)^(1/4:ℝ)*c)^I.card*K^m*(∏ i ∈ I, (1+d i)) ≤ haarExteriorWeight n ζ d I := by
  have he : K^m = (Real.sqrt K)^I.card := by rw [hI,pow_mul,Real.sq_sqrt hK]
  rw [he,← mul_pow,mul_assoc]
  unfold haarExteriorWeight
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => by linarith [hd i])
  have hp : (I.card:ℝ)^(1/4:ℝ)*n^(3/4:ℝ) = n*((I.card:ℝ)/n)^(1/4:ℝ) := by
    rw [Real.div_rpow (by positivity) hn.le]
    have hr : n^(3/4:ℝ) = n/n^(1/4:ℝ) := by
      conv_rhs => lhs; rw [← Real.rpow_one n]
      rw [← Real.rpow_sub hn]
      congr 1
      norm_num
    rw [hr]
    ring
  have hbase : (I.card:ℝ)^(1/4:ℝ)*(c*Real.sqrt K) ≤ ζ*n*(1+(I.card:ℝ)/n)^(1/4:ℝ) := by
    calc
      _ ≤ (I.card:ℝ)^(1/4:ℝ)*(ζ*n^(3/4:ℝ)) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = ζ*n*((I.card:ℝ)/n)^(1/4:ℝ) := by rw [mul_left_comm,hp,← mul_assoc]
      _ ≤ _ := by gcongr; linarith
  have hr : ((1+(I.card:ℝ)/n)^(1/4:ℝ))^I.card = (1+(I.card:ℝ)/n)^((I.card:ℝ)/4) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [← hr,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase _

end Bost.LocallyCompact.HaarWords
