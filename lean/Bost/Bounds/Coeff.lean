module

public import Bost.Bounds.Curvature
public import Bost.Bounds.Regularity
public import Bost.LocallyCompact.HaarResidualAuxiliary
public import Bost.LocallyCompact.HaarWeightedCurvature
public import Bost.LocallyCompact.CosetFieldFisher
public import Bost.An.Scalar.Scale
public import Bost.Connection.Transport

@[expose] public section

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology

namespace Bost.Bounds

open Bost.An Bost.An.Cn Bost.An.Ops Bost.LocallyCompact Bost.LocallyCompact.HaarWords

theorem exists_smoothTransition_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  obtain ⟨U, hU⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  refine ⟨max 0 U, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · rw [← Real.norm_eq_abs]
    exact (hU t ht).trans (le_max_right _ _)
  · rw [mem_Icc, not_and_or] at ht
    have h0 : deriv Real.smoothTransition t = 0 := by
      rcases ht with h | h
      · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
          filter_upwards [Iio_mem_nhds (lt_of_not_ge h)] with s hs
          exact Real.smoothTransition.zero_of_nonpos hs.le
        rw [he.deriv_eq, deriv_const]
      · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1:ℝ) := by
          filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with s hs
          exact Real.smoothTransition.one_of_one_le hs.le
        rw [he.deriv_eq, deriv_const]
    rw [h0, abs_zero]
    exact le_max_left _ _

theorem exists_mo_bound {ρ : ℝ} (hρ : 0 < ρ) : ∃ H : ℝ, 0 ≤ H ∧ ∀ t, mo ρ t ≤ H := by
  obtain ⟨C, hC⟩ := mu_cont.bounded_above_of_compact_support mu_supp
  refine ⟨ρ⁻¹ * max 0 C, by positivity, fun t => ?_⟩
  unfold mo
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hρ.le)
  have h := hC (t/ρ)
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (le_max_right _ _))

theorem exists_cutoff_bound : ∃ B : ℝ, 0 ≤ B ∧ (∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B) ∧
    (∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B) ∧ (∀ t, |deriv (scoreCutoff 0.58 0.69) t| ≤ B) := by
  obtain ⟨B₁, hB₁, h₁⟩ := exists_scoreCutoff_deriv_bound (a := 0.70) (b := 0.75) (by norm_num)
  obtain ⟨B₂, -, h₂⟩ := exists_scoreCutoff_deriv_bound (a := 0.55) (b := 0.60) (by norm_num)
  obtain ⟨B₃, -, h₃⟩ := exists_scoreCutoff_deriv_bound (a := 0.58) (b := 0.69) (by norm_num)
  exact ⟨max B₁ (max B₂ B₃), le_max_of_le_left hB₁, fun t => (h₁ t).trans (le_max_left _ _),
    fun t => (h₂ t).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun t => (h₃ t).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

theorem coeff {C₀ : ℝ} (hX : GrowthBound X C₀) (o : X) {ρ εstar : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/32)
    (hεstar : 0 < εstar) (hεstar' : εstar ≤ 1) {ζ γ : ℝ} (hζ : 0 < ζ) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hL : 1 ≤ L) (hn : 0 < (n:ℝ)) (l : ℕ)
      (_ : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl₁ : dyadicTimeScale L n l ≤ 1/32)
      (τ : ℝ), τ ∈ Icc (0:ℝ) 1 → ∀ (k : ResidualKind) (x : History G) (v : ℤ → ℝ), Monotone v →
      ∀ {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal), (∑ j, (t j:ℝ)) ≤ 9 →
      ∀ I : Finset ℤ,
      |residualWordForm k (transportForm (G := G) hX o hL hn l hl₁ hρ hρ' hεstar τ (1/8)) x v u t I| ≤
        (256:ℝ)^(m+1)*Real.exp (γ*n)*haarExteriorWeight n (64*ζ)
          (fun i => dist (kernelLabels x u i • o) (kernelLabels x u (i+1) • o)) I := by
  obtain ⟨B, hB, hcU, hcD, hcF⟩ := exists_cutoff_bound
  obtain ⟨C, hC, htr⟩ := exists_smoothTransition_deriv_bound
  obtain ⟨H, hH, hmo⟩ := exists_mo_bound hρ
  obtain ⟨U, -, hU⟩ := Scalar.cut_bound
  set K := pairingSharpness C₀ with hK
  have hK100 : 100 ≤ K := by
    rw [hK]
    unfold pairingSharpness
    nlinarith [abs_nonneg C₀]
  set A₀ := 16*B^2+68*K^2/εstar^2 with hA₀
  obtain ⟨K₀, hK₀, hcurv⟩ := curvature (G := G) (X := X) hB hC (A := A₀) (by positivity)
    hcU hcD hcF htr hρ hρ' hH hmo
  set ε := ζ/(K₀+1) with hε
  have hε0 : 0 < ε := by positivity
  have hKε : K₀*ε ≤ ζ := by
    rw [hε, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hcurv ε hε0, eventually_ge_atTop 1] with L hcL hL1
  have hr1 : (1:ℝ) ≤ L^2 := one_le_pow₀ hL1
  have hr : (0:ℝ) < L^2 := zero_lt_one.trans_le hr1
  have h₂ : ∀ z : X, (ball z (2*L^2)).Finite := hX.ball_finite (by linarith)
  have h₄ : ∀ z : X, (ball z (4*L^2)).Finite := hX.ball_finite (by linarith)
  have h₆ : ∀ z : X, (ball z (6*L^2)).Finite := hX.ball_finite (by linarith)
  have hN : ∀ z : X, (ball z (4*L^2)).ncard ≤ ⌊Real.exp (|C₀| * (4*L^2))⌋₊ := pairingRate_ncard hX hr1
  set Λ : ℕ → ℝ := fun j => pairingRate C₀ (L^2) (εstar/((j:ℝ)+2)^2) with hΛdef
  have hεj : ∀ j : ℕ, 0 < εstar/((j:ℝ)+2)^2 := fun j => div_pos hεstar (by positivity)
  have hεj1 : ∀ j : ℕ, εstar/((j:ℝ)+2)^2 ≤ 1 := fun j => by
    rw [div_le_one (by positivity)]
    nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hΛeq : ∀ j : ℕ, Λ j = K*L^2*((j:ℝ)+2)^2/εstar := fun j => by
    simp only [hΛdef, pairingRate, hK]
    field_simp
  have hΛle : ∀ j : ℕ, Λ j ≤ 4*K*L^2/εstar*(1+(j:ℝ))^2 := fun j => by
    rw [hΛeq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hεstar]
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have h2 : ((j:ℝ)+2)^2 ≤ 4*(1+(j:ℝ))^2 := by nlinarith
    have hKL : 0 ≤ K*L^2 := by positivity
    nlinarith
  have hΛ1 : ∀ j : ℕ, 1 ≤ Λ j := fun j => by
    rw [hΛeq, le_div_iff₀ hεstar, one_mul]
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have h4 : (4:ℝ) ≤ ((j:ℝ)+2)^2 := by nlinarith
    have hKL : 100 ≤ K*L^2 := by nlinarith
    nlinarith
  have hA1 : 1 ≤ 4*K*L^2/εstar := by
    rw [le_div_iff₀ hεstar, one_mul]
    nlinarith
  have hfit : ∀ j : ℕ, 16*(⌊Real.exp (|C₀| * (4*L^2))⌋₊:ℝ)*B^2*Real.exp (-(0.05*Λ j))+(17/4)*(Λ j)^2 ≤
      A₀*(L^2)^2*(1+(j:ℝ))^4 := by
    intro j
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have hc := pairingRate_count (C₀ := C₀) hr1 (hεj j) (hεj1 j)
    have h1 : (1:ℝ) ≤ (L^2)^2*(1+(j:ℝ))^4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1)
      (one_le_pow₀ (by linarith))
    have hsq : (Λ j)^2 ≤ (4*K*L^2/εstar*(1+(j:ℝ))^2)^2 :=
      pow_le_pow_left₀ (by linarith [hΛ1 j]) (hΛle j) 2
    have hB2 : 0 ≤ B^2 := sq_nonneg B
    have hfirst : 16*(⌊Real.exp (|C₀| * (4*L^2))⌋₊:ℝ)*B^2*Real.exp (-(0.05*Λ j)) ≤
        16*B^2*((L^2)^2*(1+(j:ℝ))^4) := by
      calc 16*(⌊Real.exp (|C₀| * (4*L^2))⌋₊:ℝ)*B^2*Real.exp (-(0.05*Λ j))
          = 16*B^2*((⌊Real.exp (|C₀| * (4*L^2))⌋₊:ℝ)*Real.exp (-(0.05*Λ j))) := by ring
        _ ≤ 16*B^2*1 := mul_le_mul_of_nonneg_left hc (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsecond : (17/4)*(Λ j)^2 ≤ 68*K^2/εstar^2*((L^2)^2*(1+(j:ℝ))^4) := by
      refine (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_eq ?_
      field_simp
      ring
    calc _ ≤ 16*B^2*((L^2)^2*(1+(j:ℝ))^4)+68*K^2/εstar^2*((L^2)^2*(1+(j:ℝ))^4) :=
          add_le_add hfirst hsecond
      _ = _ := by rw [hA₀]; ring
  have hcn := hcL hr Λ (fun j => zero_lt_one.trans_le (hΛ1 j)) h₂ h₄ h₆ o hN hfit
  obtain ⟨Kr, e, hKr, hreg⟩ := regularity (G := G) hr hL1 hB hC hH (by positivity : 0 ≤ A₀*(L^2)^2)
    hA1 hcU hcD hcF htr hρ hρ' hmo Λ hΛ1 hΛle h₂ h₄ h₆ o hN hfit
  have hres := eventually_residualWordForm_le (G := G) Kr Kr U e hKr hζ hγ
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hres, hnat.eventually hcn, hnat.eventually hreg] with n hres hcn hreg
  intro hL hn l hl₀ hl₁ τ hτ k x v hv m u t ht I
  have h98 : (n:ℝ)^((1:ℝ)+1/8) = (n:ℝ)^(9/8:ℝ) := by norm_num
  unfold transportForm
  rw [h98]
  have hb : Tame (kernelLabels x u) := tame_kernelLabels x u
  have hw : Monotone (kernelTimes v t) := kernelTimes_mono v hv t ht
  have hR := hreg hn l hl₀ hl₁ τ hτ (kernelTimes v t) (kernelLabels x u) hb hw
  have hKn : 0 ≤ Kr*(n:ℝ)^e := by positivity
  refine hres k _ x v hv u t ht (Kr*(n:ℝ)^(9/8:ℝ)) (Kr*(n:ℝ)^e) (by positivity) le_rfl le_rfl _
    (fun i => dist_nonneg) (fun s i => ?_) (fun ss J hs hJ => ?_) (fun s i j l => ?_) hU I
  · have h := hR i i 0 s 0 0
    dsimp only at h
    exact h.1
  · have h := hcn (zero_lt_one.trans_le hL) hn hl₀ hl₁ hτ (kernelTimes v t) hb hw ss J hJ
    dsimp only at h
    refine h.trans ?_
    have hc0 : 0 ≤ K₀*ε*(n:ℝ)^(3/4:ℝ) := by positivity
    have hwt := curvatureBound_le_haarExteriorWeight (n := (n:ℝ)) (ζ := ζ)
      (c := K₀*ε*(n:ℝ)^(3/4:ℝ)) (K := 1) hn hζ.le hc0 zero_le_one
      (by rw [Real.sqrt_one, mul_one]; exact mul_le_mul_of_nonneg_right hKε (by positivity))
      (fun i => dist (kernelLabels x u i • o) (kernelLabels x u (i+1) • o)) (fun i => dist_nonneg) hJ
    rw [one_pow, mul_one] at hwt
    calc (K₀*ε*(n:ℝ)^(3/4:ℝ)*(J.card:ℝ)^(1/4:ℝ))^J.card *
          ∏ i ∈ J, (1+dist (kernelLabels x u i • o) (kernelLabels x u (i+1) • o))
        = ((J.card:ℝ)^(1/4:ℝ)*(K₀*ε*(n:ℝ)^(3/4:ℝ)))^J.card *
          ∏ i ∈ J, (1+dist (kernelLabels x u i • o) (kernelLabels x u (i+1) • o)) := by ring
      _ ≤ _ := hwt
  · have h := hR i j l s 0 0
    dsimp only at h
    exact ⟨h.2.2.1, h.2.2.2.1.trans (by linarith), h.2.2.2.2.trans (by linarith)⟩

end Bost.Bounds
