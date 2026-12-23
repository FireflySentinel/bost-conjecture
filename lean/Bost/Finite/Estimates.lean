module

public import Bost.LocallyCompact.RelativeIndex

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace Bost.Finite

open Bost.LocallyCompact

section Single

variable {D : Type*} [NormedRing D]

theorem norm_le_add_of_sub {R R' : D} {M ρ : ℝ} (hR : ‖R‖ ≤ M) (h : ‖R-R'‖ ≤ ρ) : ‖R'‖ ≤ M+ρ := by
  calc ‖R'‖ = ‖R-(R-R')‖ := by rw [sub_sub_cancel]
    _ ≤ ‖R‖+‖R-R'‖ := norm_sub_le _ _
    _ ≤ M+ρ := add_le_add hR h

theorem near_estimates {c : Proj.Scale} {e f R S R' S' : D}
    (g : Proj.Grading c e f) (h : Proj.Graded e f R S) {M δ ρ : ℝ} (hM : 1 ≤ M) (hρ : ρ ≤ 1)
    (hOne : ‖(1:D)‖ ≤ 1) (he : ‖e‖ ≤ 1) (hf : ‖f‖ ≤ 1) (hR : ‖R‖ ≤ M) (hS : ‖S‖ ≤ M)
    (hd : ‖R*S-S*R‖ ≤ δ) (hq : ‖S^2-(R^2-R^3)‖ ≤ δ) (hR' : ‖R-R'‖ ≤ ρ) (hS' : ‖S-S'‖ ≤ ρ) :
    ‖relativeIndex e f R S-relativeIndex e f R S*relativeIndex e f R S‖ ≤ 11*M^2*δ ∧
      ‖relativeIndex e f R' S'‖ ≤ 6*(M+1)^2 ∧
      ‖relativeIndex e f R' S'-relativeIndex e f R S‖ ≤ 8*(M+1)*ρ ∧
      ‖relativeIndex e f R' S'-relativeIndex e f R' S'*relativeIndex e f R' S'‖ ≤
        11*M^2*δ+(1+6*(M+1)^2+6*M^2)*(8*(M+1)*ρ) := by
  set E := relativeIndex e f R S
  set T := relativeIndex e f R' S'
  have hM1 : 1 ≤ M+1 := by linarith
  have hRn : ‖R'‖ ≤ M+1 := (norm_le_add_of_sub hR hR').trans (by linarith)
  have hSn : ‖S'‖ ≤ M+1 := (norm_le_add_of_sub hS hS').trans (by linarith)
  have hE : ‖E-E*E‖ ≤ 11*M^2*δ := by
    rw [norm_sub_rev, ← pow_two]
    exact norm_relativeIndex_defect_le_of_le g h hM hOne he hf hR hS hd hq
  have hEn : ‖E‖ ≤ 6*M^2 := norm_relativeIndex_le_of_le hM hOne he hf hR hS
  have hTn : ‖T‖ ≤ 6*(M+1)^2 := norm_relativeIndex_le_of_le hM1 hOne he hf hRn hSn
  have hTE : ‖T-E‖ ≤ 8*(M+1)*ρ := by
    rw [norm_sub_rev]
    exact norm_relativeIndex_sub_le_of_le hM1 hOne he hf (hR.trans (by linarith)) hRn hSn hR' hS'
  refine ⟨hE, hTn, hTE, ?_⟩
  refine (norm_sub_mul_self_le_of_near T E).trans ?_
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hR'
  gcongr

end Single

section Asymptotic

theorem eventually_const_le_exp (K : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, K ≤ Real.exp (γ*n) :=
  (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)).eventually_ge_atTop K

theorem eventually_mul_le_sq (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, A*n ≤ c*(n:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop ⌈A/c⌉₊] with n hn
  have hn' : A/c ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have : A ≤ c*n := by rwa [div_le_iff₀ hc, mul_comm] at hn'
  nlinarith

theorem tendsto_const_mul_exp_neg {K c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => K*Real.exp (-c*n)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hc) :
      Tendsto (fun n : ℕ => c*(n:ℝ)) atTop atTop)
  simpa [neg_mul] using h.const_mul K

theorem scale_bounds_aux {M δ ρ E3 E5 E6 E8 En : ℝ} (hM1 : 1 ≤ M) (hρ0 : 0 ≤ ρ)
    (h24 : 24 ≤ M) (h507 : 507 ≤ M) (hE3 : E3 = M*M^2) (hE5 : E5 = M*E6)
    (hM3ρ : M^3*ρ = E6) (hM2δ : M^2*δ ≤ E6) (hM2δ' : 11*(M^2*δ) ≤ En) (hMρ : M*ρ = E8)
    (hδM : δ*M ≤ En) (hδ1 : δ ≤ En) (hE6 : 0 ≤ E6) :
    6*(M+1)^2 ≤ E3 ∧
      11*M^2*δ+(1+6*(M+1)^2+6*M^2)*(8*(M+1)*ρ) ≤ E5 ∧
      11*M^2*δ ≤ En ∧
      8*(M+1)*ρ ≤ 16*E8 ∧
      δ*(M+1) ≤ 2*En := by
  have hM0 : 0 ≤ M := by linarith
  have hM2 : 1 ≤ M^2 := one_le_pow₀ hM1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (M+1)^2 ≤ 4*M^2 := by nlinarith
    have h2 : 24*M^2 ≤ M*M^2 := mul_le_mul_of_nonneg_right h24 (by positivity)
    rw [hE3]; linarith
  · have h1 : 1+6*(M+1)^2+6*M^2 ≤ 31*M^2 := by nlinarith
    have h2 : 8*(M+1)*ρ ≤ 16*(M*ρ) := by nlinarith
    have hA : (1+6*(M+1)^2+6*M^2)*(8*(M+1)*ρ) ≤ 496*E6 := by
      calc _ ≤ (31*M^2)*(16*(M*ρ)) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 496*(M^3*ρ) := by ring
        _ = 496*E6 := by rw [hM3ρ]
    have hB : 11*M^2*δ ≤ 11*E6 := by nlinarith
    have hC : 507*E6 ≤ M*E6 := mul_le_mul_of_nonneg_right h507 hE6
    rw [hE5]; linarith
  · linarith
  · rw [← hMρ]; nlinarith
  · calc δ*(M+1) = δ*M+δ := by ring
      _ ≤ 2*En := by linarith

theorem exp_mul_nat_identities (γ c : ℝ) (n : ℕ) :
    Real.exp ((3*γ)*n) = Real.exp (γ*n)*Real.exp (γ*n)^2 ∧
      Real.exp (-(5*γ)*n) = Real.exp (γ*n)*Real.exp (-(6*γ)*n) ∧
      Real.exp (γ*n)^3*Real.exp (-(9*γ)*n) = Real.exp (-(6*γ)*n) ∧
      Real.exp (γ*n)*Real.exp (-(9*γ)*n) = Real.exp (-(8*γ)*n) ∧
      Real.exp (γ*n)^2*Real.exp (-c*(n:ℝ)^2) = Real.exp (2*γ*n-c*(n:ℝ)^2) ∧
      Real.exp (-c*(n:ℝ)^2)*Real.exp (γ*n) = Real.exp (γ*n-c*(n:ℝ)^2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [pow_two, pow_three, ← Real.exp_add] <;> congr 1 <;> ring

theorem eventually_scale_bounds {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ Real.exp (γ*n) ∧ Real.exp (-(9*γ)*n) ≤ 1 ∧
      6*(Real.exp (γ*n)+1)^2 ≤ Real.exp ((3*γ)*n) ∧
      11*Real.exp (γ*n)^2*Real.exp (-c*(n:ℝ)^2)+
          (1+6*(Real.exp (γ*n)+1)^2+6*Real.exp (γ*n)^2)*
            (8*(Real.exp (γ*n)+1)*Real.exp (-(9*γ)*n)) ≤ Real.exp (-(5*γ)*n) ∧
      11*Real.exp (γ*n)^2*Real.exp (-c*(n:ℝ)^2) ≤ Real.exp (-1*n) ∧
      8*(Real.exp (γ*n)+1)*Real.exp (-(9*γ)*n) ≤ 16*Real.exp (-(8*γ)*n) ∧
      Real.exp (-c*(n:ℝ)^2)*(Real.exp (γ*n)+1) ≤ 2*Real.exp (-1*n) := by
  filter_upwards [eventually_const_le_exp 24 hγ, eventually_const_le_exp 507 hγ,
    eventually_mul_le_sq (8*γ) hc, eventually_mul_le_sq (Real.log 11+2*γ+1) hc,
    eventually_mul_le_sq (γ+1) hc, eventually_ge_atTop 1] with n h24 h507 hsq₁ hsq₂ hsq₃ hn1
  obtain ⟨i3, i5, i6, i8, i2δ, iδM⟩ := exp_mul_nat_identities γ c n
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hM1 : 1 ≤ Real.exp (γ*n) := Real.one_le_exp (by positivity)
  have hρ1 : Real.exp (-(9*γ)*n) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hM2δ : Real.exp (γ*n)^2*Real.exp (-c*(n:ℝ)^2) ≤ Real.exp (-(6*γ)*n) := by
    rw [i2δ]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hlog : 0 < Real.log 11 := Real.log_pos (by norm_num)
  have hM2δ' : 11*(Real.exp (γ*n)^2*Real.exp (-c*(n:ℝ)^2)) ≤ Real.exp (-1*n) := by
    rw [i2δ]
    conv_lhs => rw [show (11:ℝ) = Real.exp (Real.log 11) from (Real.exp_log (by norm_num)).symm]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hδM : Real.exp (-c*(n:ℝ)^2)*Real.exp (γ*n) ≤ Real.exp (-1*n) := by
    rw [iδM]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hδ1 : Real.exp (-c*(n:ℝ)^2) ≤ Real.exp (-1*n) := Real.exp_le_exp.mpr (by nlinarith)
  obtain ⟨a1, a2, a3, a4, a5⟩ := scale_bounds_aux hM1 (Real.exp_nonneg _) h24 h507
    i3 i5 i6 hM2δ hM2δ' i8 hδM hδ1 (Real.exp_nonneg _)
  exact ⟨hM1, hρ1, a1, a2, a3, a4, a5⟩

end Asymptotic

end Bost.Finite
