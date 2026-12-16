import Bost.An.Channel.Higher
import Bost.An.Channel.Gain
import Bost.An.Channel.SummaryPattern

/-! # Spatial summary channels at the original and enlarged radius -/
noncomputable section
namespace Bost.An.Ch
variable {H : Type} [Group H] {r m : ℕ} {L : WordLen H} {r' N ε t γ a B : ℝ}

def Summary.channel (S : Summary L r r' N ε m) (hr : 0 < r') (hB : S.Higher B)
    (ha : ∀ d : ℝ, 0 ≤ d → 32*(S.cuts.C+N^2)*(d/r)^2 ≤ (a*(1+d))^2) :
    SpatialChannel L r r' ε a B where
  toSmoothField := S.field
  K := S.K
  patterns := S.patternY
  K_patterns := S.patternK
  K_symm l k := congrArg (fun x : ℝ => x/2) (add_comm (S.cross l k) (S.cross k l))
  K_abs := S.K_bound
  K_inv g l k := congrArg (fun x : ℝ => x/2)
    (congrArg₂ (· + ·) (S.cross_left g l k) (S.cross_left g k l))
  mass P _ := S.mass P
  gain _ _ U P hs hp hm Q hq := S.gain ⟨U,P,hs,hp,hm⟩ hr Q hq
  deriv_zero _ _ g h o he := Dd_eq_zero (fun P => S.nn P o) (jump g h) he
  fisher _ hp g h := (S.fisher hp g h).trans (ha _ (Nat.cast_nonneg _))
  deriv_bound := hB

def coeff (c : Cuts) (γ : ℝ) := √(32*(c.C+(rate γ)^2))

theorem coeff_bound (c : Cuts) (γ : ℝ) {r u t d : ℝ} (hr : 1 ≤ r) (hu : 1 ≤ u) (ht : 1 ≤ t)
    (hd : 0 ≤ d) :
    32*(c.C+(rate γ*r*t*u^4)^2)*(d/r)^2 ≤
      (coeff c γ*t^10*u^10*(1+d))^2 := by
  have hc := c.nn
  have hr' := zero_lt_one.trans_le hr
  have ht' := zero_lt_one.trans_le ht
  have hu' := zero_lt_one.trans_le hu
  have hm : 1 ≤ r*t*u^4 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hr ht) (one_le_pow₀ hu)
  have he := mul_le_mul_of_nonneg_left (one_le_pow₀ hm (n := 2)) hc
  calc
    _ ≤ 32*((c.C+(rate γ)^2)*(r*t*u^4)^2)*(d/r)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith
    _ = (coeff c γ*t*u^4*d)^2 := by
        rw [mul_pow (coeff c γ*t*u^4),mul_pow (coeff c γ*t),mul_pow (coeff c γ),coeff,
          Real.sq_sqrt (by positivity)]
        field_simp
    _ ≤ _ := by
        have h₁ : t ≤ t^10 := le_self_pow₀ ht (by decide)
        have h₂ : u^4 ≤ u^10 := pow_le_pow_right₀ hu (by decide)
        have h₃ : d ≤ 1+d := le_add_of_nonneg_left zero_le_one
        have h₄ : 0 ≤ coeff c γ := Real.sqrt_nonneg _
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ h₄) h₂
            (by positivity) (by positivity)) h₃ hd (by positivity)) _

theorem build (c : Cuts) (T : Tests L r r') (hγ : 1 ≤ γ) (hr : 1 ≤ r)
    (hL : ∀ k, k ≤ 22*r → ((ballF L k).card : ℝ) ≤ Real.exp (γ*r))
    (ht : 1 ≤ t) (hc : (Fintype.card T.I : ℝ) ≤ Real.exp (γ*t)) (hr' : 0 < r') :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/1000 → ∀ B, C*ε⁻¹^k ≤ B →
      Nonempty (SpatialChannel L r r' ε (coeff c γ*t^10*ε⁻¹^10) B) := by
  obtain ⟨K,k,hK,h⟩ := Summary.higher c T hr
  have hg : 0 < γ := by linarith
  have ht' : 0 < t := by linarith
  have ha : 1 ≤ rate γ := by unfold rate; nlinarith
  have hb : 1 ≤ rate γ*r*t :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha (by exact_mod_cast hr)) ht
  refine ⟨K*(rate γ*r*t)^k,4*k,mul_nonneg hK (pow_nonneg (zero_le_one.trans hb) _),?_⟩
  intro ε he he' B hB
  obtain ⟨m,hp⟩ := precision T hγ hr hL ht hc he he'
  have hu : 1 ≤ ε⁻¹ := (one_le_inv₀ he).mpr (by linarith)
  have hh := h _ _ _ m (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hu (n := 4)))
    le_rfl he he' hp
  rw [pow_mul] at hB
  refine ⟨Summary.channel _ hr' (Summary.higher_mono hh ?_) ?_⟩
  · rw [mul_pow,← mul_assoc]
    exact hB
  · exact fun d hd => coeff_bound c γ (by exact_mod_cast hr) hu ht hd

theorem channels (L : WordLen H) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ r : ℕ, 1 ≤ r → ∃ (B₀ : ℝ) (e : ℕ),
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/1000 →
      Nonempty (SpatialChannel L r (6 * r) ε (C₀ * (ε⁻¹)^10) (B₀ * (ε⁻¹)^e)) ∧
      Nonempty (SpatialChannel L r r ε (C₀ * r^10 * (ε⁻¹)^10) (B₀ * (ε⁻¹)^e)) := by
  obtain ⟨γ,hγ,hL⟩ := exists_growth L
  obtain ⟨c⟩ := cuts
  have hg : 0 < γ := by linarith
  have hC := c.nn
  refine ⟨coeff c γ,by unfold coeff rate; positivity,fun r hr => ?_⟩
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨K,k,hK,hk⟩ := build c (Tests.early L hr) hγ hr (fun i hi => hL r i hr hi)
    (t := 1) le_rfl (by
      change (Fintype.card Unit:ℝ) ≤ _
      simpa using (Real.one_le_exp_iff.mpr hg.le)) (by positivity)
  obtain ⟨D,d,hD,hd⟩ := build c (Tests.late L r) hγ hr (fun i hi => hL r i hr hi)
    (t := r) (by exact_mod_cast hr) (by
      change (Fintype.card ↥(ballF L (4*r)):ℝ) ≤ _
      rw [Fintype.card_coe]; exact hL _ _ hr (by omega)) hr'
  refine ⟨K+D,k+d,fun ε he he' => ?_⟩
  have hu : 1 ≤ ε⁻¹ := (one_le_inv₀ he).mpr (by linarith)
  constructor
  · have h := hk ε he he' ((K+D)*ε⁻¹^(k+d))
      (mul_le_mul (le_add_of_nonneg_right hD) (pow_le_pow_right₀ hu (by omega))
        (by positivity) (by positivity))
    simpa only [one_pow,mul_one] using h
  · exact hd ε he he' _ (mul_le_mul (le_add_of_nonneg_left hK)
      (pow_le_pow_right₀ hu (by omega)) (by positivity) (by positivity))

end Bost.An.Ch
