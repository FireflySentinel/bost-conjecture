module

public import Bost.Index.ResidualJetBounds
public import Bost.Index.RemaindersAnalytic

@[expose] public section

noncomputable section
open Set Function Filter
open scoped Classical ContDiff

namespace Bost.Index

theorem degreeBase_one {A : ℝ} (hA : 1 ≤ A) (k : ℕ) : 1 ≤ degreeBase A k :=
  one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num))

theorem degreeBase_pow_mono {A : ℝ} (hA : 1 ≤ A) {d k : ℕ} (h : d ≤ k) :
    (degreeBase A d)^d ≤ (degreeBase A k)^k :=
  (pow_le_pow_left₀ (by unfold degreeBase; positivity) (degreeBase_mono (zero_le_one.trans hA) h) _).trans
    (pow_le_pow_right₀ (degreeBase_one hA k) h)

def timeJetMajorant (A B C : ℝ) (d q m : ℕ) : ℝ :=
  C ^ m * (1+(m:ℝ))^q * (degreeBase A (d+m))^(d+m) * B^m / m.factorial

theorem timeJetMajorant_nonneg {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (d q m : ℕ) :
    0 ≤ timeJetMajorant A B C d q m := by unfold timeJetMajorant degreeBase; positivity

theorem timeJetMajorant_le {A B C : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (d q m : ℕ) :
    timeJetMajorant A B C d q m ≤ A^d * (1+(d:ℝ))^d *
      majorant (max 1 (A*B*C*(1+(d:ℝ))^(3/4:ℝ))) 0 (q+d) m := by
  let E := 1+(d:ℝ)
  let M := max 1 (A*B*C*E^(3/4:ℝ))
  have hE : 1 ≤ E := by dsimp [E]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hM : 1 ≤ M := le_max_left _ _
  have hm : 1+(m:ℝ) ≤ 1+(d:ℝ)+(m:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hd : (1+((d+m:ℕ):ℝ)) ≤ E*(1+(m:ℝ)) := by
    push_cast; dsimp [E]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) m)]
  have he : (1+((d+m:ℕ):ℝ))^(3/4:ℝ) ≤ E^(3/4:ℝ)*(1+(m:ℝ))^(3/4:ℝ) := by
    rw [← Real.mul_rpow (by linarith) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hd (by norm_num)
  have he' : (E*(1+(m:ℝ))) ^ (3/4:ℝ) ≤ E*(1+(m:ℝ)) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (one_le_mul_of_one_le_of_one_le hE (le_add_of_nonneg_right (Nat.cast_nonneg _))) (by norm_num : (3/4:ℝ) ≤ 1)
  have hd' : (1+((d+m:ℕ):ℝ))^(3/4:ℝ) ≤ E*(1+(m:ℝ)) :=
    (Real.rpow_le_rpow (by positivity) hd (by norm_num)).trans he'
  unfold timeJetMajorant degreeBase majorant
  rw [pow_add]
  calc
    _ ≤ C^m*(1+(m:ℝ))^q*((A*(E*(1+(m:ℝ))))^d*
        (A*(E^(3/4:ℝ)*(1+(m:ℝ))^(3/4:ℝ)))^m)*B^m/m.factorial := by
      gcongr
    _ = A^d * E^d * ((A*B*C*E^(3/4:ℝ))^m * (1+(m:ℝ))^(q+d) * (1+(m:ℝ))^((3/4:ℝ)*(m:ℝ)) / m.factorial) := by
      rw [Real.rpow_mul_natCast (by positivity),pow_add]
      simp only [mul_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [zero_add,Nat.cast_zero,add_zero]
      have hp : (A*B*C*E^(3/4:ℝ))^m ≤ M^(m+1) :=
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans (pow_le_pow_right₀ hM (Nat.le_succ _))
      change _ ≤ M^(m+1)*(1+(m:ℝ))^(q+d)*(1+(m:ℝ))^((3/4:ℝ)*(m:ℝ))/m.factorial
      gcongr

theorem summable_timeJetMajorant {A B C : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (d q : ℕ) :
    Summable (timeJetMajorant A B C d q) := by
  let M := max 1 (A*B*C*(1+(d:ℝ))^(3/4:ℝ))
  refine ((summable_majorant (C := M) ((zero_le_one : (0:ℝ)≤1).trans (le_max_left _ _)) 0 (q+d)).mul_left
    (A^d*(1+(d:ℝ))^d)).of_norm_bounded fun m => ?_
  rw [Real.norm_of_nonneg (timeJetMajorant_nonneg (zero_le_one.trans hA) hB hC d q m)]
  exact timeJetMajorant_le hA hB hC d q m

end Bost.Index
