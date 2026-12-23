module

public import Mathlib.Analysis.Complex.Hadamard

@[expose] public section

open Set Filter Topology Complex

namespace Bost.Lafforgue

noncomputable def stripCoeff (a e₀ e₁ : ℝ) (z : ℂ) : ℂ :=
  if a = 0 then 0 else Complex.exp (((1-z)*(e₀:ℂ)+z*(e₁:ℂ))*(Real.log a:ℂ))

theorem stripCoeff_diff (a e₀ e₁ : ℝ) : Differentiable ℂ (stripCoeff a e₀ e₁) := by
  change Differentiable ℂ (fun z => stripCoeff a e₀ e₁ z)
  by_cases h : a = 0
  · simp only [stripCoeff,h]
    exact differentiable_const _
  · simp only [stripCoeff,ite_eq_right h]
    fun_prop

theorem stripCoeff_norm {a : ℝ} (ha : 0 < a) (e₀ e₁ : ℝ) (z : ℂ) :
    ‖stripCoeff a e₀ e₁ z‖ = a^((1-z.re)*e₀+z.re*e₁) := by
  rw [stripCoeff,ite_eq_right ha.ne',Complex.norm_exp,Real.rpow_def_of_pos ha]
  congr 1
  simp [Complex.mul_re,Complex.add_re,Complex.sub_re]
  ring

theorem stripCoeff_norm_rpow {a : ℝ} (ha : 0 ≤ a) {p e₀ e₁ : ℝ} (hp : 0 < p)
    (z : ℂ) (he : 0 < (1-z.re)*e₀+z.re*e₁) : ‖stripCoeff a e₀ e₁ z‖^p = a^(((1-z.re)*e₀+z.re*e₁)*p) := by
  by_cases h : a = 0
  · subst a
    rw [stripCoeff,ite_eq_left rfl,norm_zero,Real.zero_rpow hp.ne']
    rw [Real.zero_rpow (mul_pos he hp).ne']
  · rw [stripCoeff_norm (lt_of_le_of_ne ha (Ne.symm h)),← Real.rpow_mul ha]

end Bost.Lafforgue

namespace Bost.Lafforgue

theorem stripCoeff_atReal {a : ℝ} (ha : 0 ≤ a) {e₀ e₁ θ : ℝ}
    (h : (1-θ)*e₀+θ*e₁ = 1) :
    stripCoeff a e₀ e₁ (θ:ℂ) = a := by
  by_cases hz : a = 0
  · simp [stripCoeff,hz]
  · rw [stripCoeff,ite_eq_right hz]
    have he : (1-(θ:ℂ))*(e₀:ℂ)+(θ:ℂ)*(e₁:ℂ) = 1 := by exact_mod_cast h
    rw [he,one_mul,← Complex.ofReal_exp,Real.exp_log (lt_of_le_of_ne ha (Ne.symm hz))]

theorem stripCoeff_bound (a e₀ e₁ : ℝ) (z : ℂ) (hz₀ : 0 ≤ z.re) (hz₁ : z.re ≤ 1) :
    ‖stripCoeff a e₀ e₁ z‖ ≤ Real.exp ((|e₀| + |e₁|)*|Real.log a|) := by
  by_cases ha : a = 0
  · rw [stripCoeff,ite_eq_left ha,norm_zero]
    exact (Real.exp_pos _).le
  · rw [stripCoeff,ite_eq_right ha,Complex.norm_exp]
    apply Real.exp_le_exp.2
    calc _ = (((1-z.re)*e₀+z.re*e₁)*Real.log a) := by simp [Complex.mul_re,Complex.add_re,Complex.sub_re]
      _ ≤ |((1-z.re)*e₀+z.re*e₁)*Real.log a| := le_abs_self _
      _ = |(1-z.re)*e₀+z.re*e₁| * |Real.log a| := abs_mul _ _
      _ ≤ (|(1-z.re)*e₀| + |z.re*e₁|)*|Real.log a| := mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hz₁),abs_of_nonneg hz₀]
        exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
          (mul_le_of_le_one_left (abs_nonneg _) hz₁)) (abs_nonneg _)

theorem finite_bilinear_interpolation {I J : Type*} [Fintype I] [Fintype J]
    (T : I → J → ℂ) (w : I → ℝ) (v : J → ℝ)
    {p p₀ p₁ q q₀ q₁ θ M₀ M₁ : ℝ}
    (hp : 0 < p) (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hq : 0 < q) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hpθ : (1-θ)*(p/p₀)+θ*(p/p₁)=1) (hqθ : (1-θ)*(q/q₀)+θ*(q/q₁)=1)
    (h₀ : ∀ x : I → ℂ, ∀ y : J → ℂ, (∑ i,w i*‖x i‖^p₀) ≤ 1 → (∑ j,v j*‖y j‖^q₀) ≤ 1 →
      ‖∑ i,∑ j,T i j*x i*y j‖ ≤ M₀)
    (h₁ : ∀ x : I → ℂ, ∀ y : J → ℂ, (∑ i,w i*‖x i‖^p₁) ≤ 1 → (∑ j,v j*‖y j‖^q₁) ≤ 1 →
      ‖∑ i,∑ j,T i j*x i*y j‖ ≤ M₁)
    (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (haN : (∑ i,w i*(a i)^p) ≤ 1) (hbN : (∑ j,v j*(b j)^q) ≤ 1) :
    ‖∑ i,∑ j,T i j*(a i:ℂ)*(b j:ℂ)‖ ≤ M₀^(1-θ)*M₁^θ := by
  let x := fun z i => stripCoeff (a i) (p/p₀) (p/p₁) z
  let y := fun z j => stripCoeff (b j) (q/q₀) (q/q₁) z
  let F := fun z : ℂ => ∑ i,∑ j,T i j*x z i*y z j
  have hd : Differentiable ℂ F := by
    have he : F = ∑ i : I, ∑ j : J, fun z => T i j*x z i*y z j := by funext z; simp [F,Finset.sum_apply]
    rw [he]
    apply Differentiable.sum
    intro i _
    apply Differentiable.sum
    intro j _
    exact ((differentiable_const _).mul (stripCoeff_diff _ _ _)).mul (stripCoeff_diff _ _ _)
  have hB : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ i,∑ j,‖T i j‖ * Real.exp ((|p/p₀| + |p/p₁|)*|Real.log (a i)|) *
      Real.exp ((|q/q₀| + |q/q₁|)*|Real.log (b j)|),?_⟩
    rintro r ⟨z,hz,rfl⟩
    have hz₀ : 0 ≤ z.re := hz.1
    have hz₁ : z.re ≤ 1 := hz.2
    change ‖F z‖ ≤ _
    calc _ ≤ ∑ i,‖∑ j,T i j*x z i*y z j‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul,norm_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (stripCoeff_bound _ _ _ z hz₀ hz₁) (norm_nonneg _))
          (stripCoeff_bound _ _ _ z hz₀ hz₁) (norm_nonneg _) (by positivity))
  have hX₀ (z : ℂ) (hz : z.re = 0) (i : I) : ‖x z i‖^p₀ = (a i)^p := by
    unfold x
    rw [stripCoeff_norm_rpow (ha i) hp₀ z (by rw [hz]; simp; positivity),hz]
    simp only [sub_zero,one_mul,zero_mul,add_zero,div_mul_cancel₀ _ hp₀.ne']
  have hY₀ (z : ℂ) (hz : z.re = 0) (j : J) : ‖y z j‖^q₀ = (b j)^q := by
    unfold y
    rw [stripCoeff_norm_rpow (hb j) hq₀ z (by rw [hz]; simp; positivity),hz]
    simp only [sub_zero,one_mul,zero_mul,add_zero,div_mul_cancel₀ _ hq₀.ne']
  have hX₁ (z : ℂ) (hz : z.re = 1) (i : I) : ‖x z i‖^p₁ = (a i)^p := by
    unfold x
    rw [stripCoeff_norm_rpow (ha i) hp₁ z (by rw [hz]; simp; positivity),hz]
    simp only [sub_self,zero_mul,one_mul,zero_add,div_mul_cancel₀ _ hp₁.ne']
  have hY₁ (z : ℂ) (hz : z.re = 1) (j : J) : ‖y z j‖^q₁ = (b j)^q := by
    unfold y
    rw [stripCoeff_norm_rpow (hb j) hq₁ z (by rw [hz]; simp; positivity),hz]
    simp only [sub_self,zero_mul,one_mul,zero_add,div_mul_cancel₀ _ hq₁.ne']
  have h₀' (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {0}) : ‖F z‖ ≤ M₀ := by
    apply h₀
    · simpa only [hX₀ z hz] using haN
    · simpa only [hY₀ z hz] using hbN
  have h₁' (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {1}) : ‖F z‖ ≤ M₁ := by
    apply h₁
    · simpa only [hX₁ z hz] using haN
    · simpa only [hY₁ z hz] using hbN
  have hθ : (θ:ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by exact ⟨by simpa using hθ₀,by simpa using hθ₁⟩
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hθ
    ⟨hd.differentiableOn,hd.continuous.continuousOn⟩ hB h₀' h₁'
  simpa only [F,x,y,stripCoeff_atReal (ha _) hpθ,stripCoeff_atReal (hb _) hqθ,Complex.ofReal_re] using h

noncomputable def stripWeightCoeff (a e₀ e₁ r₀ r₁ : ℝ) (z : ℂ) : ℂ :=
  stripCoeff a e₀ e₁ z * Complex.exp ((1-z)*(r₀:ℂ)+z*(r₁:ℂ))

theorem stripWeightCoeff_diff (a e₀ e₁ r₀ r₁ : ℝ) :
    Differentiable ℂ (stripWeightCoeff a e₀ e₁ r₀ r₁) := by
  exact (stripCoeff_diff _ _ _).mul (by fun_prop)

theorem stripWeightCoeff_atReal {a e₀ e₁ r₀ r₁ θ : ℝ} (ha : 0 ≤ a)
    (h : (1-θ)*e₀+θ*e₁ = 1) :
    stripWeightCoeff a e₀ e₁ r₀ r₁ (θ:ℂ) = ((a*Real.exp ((1-θ)*r₀+θ*r₁):ℝ):ℂ) := by
  rw [stripWeightCoeff,stripCoeff_atReal ha h,Complex.ofReal_mul,Complex.ofReal_exp]
  congr 1
  push_cast
  rfl

theorem stripWeightCoeff_norm_rpow {a e₀ e₁ r₀ r₁ p : ℝ} (ha : 0 ≤ a) (hp : 0 < p)
    (z : ℂ) (he : 0 < (1-z.re)*e₀+z.re*e₁) :
    ‖stripWeightCoeff a e₀ e₁ r₀ r₁ z‖^p * Real.exp (-(((1-z.re)*r₀+z.re*r₁)*p)) =
      a^(((1-z.re)*e₀+z.re*e₁)*p) := by
  rw [stripWeightCoeff,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _),stripCoeff_norm_rpow ha hp z he,Complex.norm_exp]
  have hre : (((1-z)*(r₀:ℂ)+z*(r₁:ℂ))).re = (1-z.re)*r₀+z.re*r₁ := by simp [Complex.mul_re,Complex.add_re,Complex.sub_re]
  rw [hre,← Real.exp_mul, mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem stripWeightCoeff_bound (a e₀ e₁ r₀ r₁ : ℝ) (z : ℂ) (hz₀ : 0 ≤ z.re) (hz₁ : z.re ≤ 1) :
    ‖stripWeightCoeff a e₀ e₁ r₀ r₁ z‖ ≤ Real.exp ((|e₀|+|e₁|) * |Real.log a|) * Real.exp (|r₀|+|r₁|) := by
  rw [stripWeightCoeff,norm_mul,Complex.norm_exp]
  apply mul_le_mul (stripCoeff_bound _ _ _ _ hz₀ hz₁) _ (Real.exp_pos _).le (Real.exp_pos _).le
  apply Real.exp_le_exp.2
  have hre : (((1-z)*(r₀:ℂ)+z*(r₁:ℂ))).re = (1-z.re)*r₀+z.re*r₁ := by simp [Complex.mul_re,Complex.add_re,Complex.sub_re]
  rw [hre]
  calc _ ≤ |(1-z.re)*r₀+z.re*r₁| := le_abs_self _
    _ ≤ |(1-z.re)*r₀| + |z.re*r₁| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hz₁),abs_of_nonneg hz₀]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith)) (mul_le_of_le_one_left (abs_nonneg _) hz₁)

theorem finite_weighted_bilinear_interpolation {I J : Type*} [Fintype I] [Fintype J]
    (T : I → J → ℂ) (w : I → ℝ) (v : J → ℝ) (r₀ r₁ : I → ℝ) (s₀ s₁ : J → ℝ)
    {p p₀ p₁ q q₀ q₁ θ M₀ M₁ : ℝ}
    (hp : 0 < p) (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hq : 0 < q) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hpθ : (1-θ)*(p/p₀)+θ*(p/p₁)=1) (hqθ : (1-θ)*(q/q₀)+θ*(q/q₁)=1)
    (h₀ : ∀ x : I → ℂ, ∀ y : J → ℂ,
      (∑ i,w i*(‖x i‖^p₀ * Real.exp (-(r₀ i*p₀)))) ≤ 1 → (∑ j,v j*(‖y j‖^q₀ * Real.exp (-(s₀ j*q₀)))) ≤ 1 →
      ‖∑ i,∑ j,T i j*x i*y j‖ ≤ M₀)
    (h₁ : ∀ x : I → ℂ, ∀ y : J → ℂ,
      (∑ i,w i*(‖x i‖^p₁ * Real.exp (-(r₁ i*p₁)))) ≤ 1 → (∑ j,v j*(‖y j‖^q₁ * Real.exp (-(s₁ j*q₁)))) ≤ 1 →
      ‖∑ i,∑ j,T i j*x i*y j‖ ≤ M₁)
    (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (haN : (∑ i,w i*(a i)^p) ≤ 1) (hbN : (∑ j,v j*(b j)^q) ≤ 1) :
    ‖∑ i,∑ j,T i j*((a i*Real.exp ((1-θ)*r₀ i+θ*r₁ i):ℝ):ℂ)*
      ((b j*Real.exp ((1-θ)*s₀ j+θ*s₁ j):ℝ):ℂ)‖ ≤ M₀^(1-θ)*M₁^θ := by
  let x := fun z i => stripWeightCoeff (a i) (p/p₀) (p/p₁) (r₀ i) (r₁ i) z
  let y := fun z j => stripWeightCoeff (b j) (q/q₀) (q/q₁) (s₀ j) (s₁ j) z
  let F := fun z : ℂ => ∑ i,∑ j,T i j*x z i*y z j
  have hd : Differentiable ℂ F := by
    have he : F = ∑ i : I, ∑ j : J, fun z => T i j*x z i*y z j := by funext z; simp [F,Finset.sum_apply]
    rw [he]
    apply Differentiable.sum
    intro i _
    apply Differentiable.sum
    intro j _
    exact ((differentiable_const _).mul (stripWeightCoeff_diff _ _ _ _ _)).mul (stripWeightCoeff_diff _ _ _ _ _)
  have hB : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    let A := fun i => Real.exp ((|p/p₀|+|p/p₁|) * |Real.log (a i)|) * Real.exp (|r₀ i|+|r₁ i|)
    let B := fun j => Real.exp ((|q/q₀|+|q/q₁|) * |Real.log (b j)|) * Real.exp (|s₀ j|+|s₁ j|)
    refine ⟨∑ i,∑ j,‖T i j‖*A i*B j,?_⟩
    rintro r ⟨z,hz,rfl⟩
    have hz₀ : 0 ≤ z.re := hz.1
    have hz₁ : z.re ≤ 1 := hz.2
    change ‖F z‖ ≤ _
    calc _ ≤ ∑ i,‖∑ j,T i j*x z i*y z j‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul,norm_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (stripWeightCoeff_bound _ _ _ _ _ z hz₀ hz₁) (norm_nonneg _))
          (stripWeightCoeff_bound _ _ _ _ _ z hz₀ hz₁) (norm_nonneg _) (by dsimp [A]; positivity))
  have hX₀ (z : ℂ) (hz : z.re = 0) (i : I) :
      ‖x z i‖^p₀ * Real.exp (-(r₀ i*p₀)) = (a i)^p := by
    unfold x
    have h := stripWeightCoeff_norm_rpow (ha i) hp₀ z (by rw [hz]; simp; positivity) (r₀ := r₀ i) (r₁ := r₁ i) (e₀ := p/p₀) (e₁ := p/p₁)
    simpa only [hz,sub_zero,one_mul,zero_mul,add_zero,div_mul_cancel₀ _ hp₀.ne'] using h
  have hY₀ (z : ℂ) (hz : z.re = 0) (j : J) :
      ‖y z j‖^q₀ * Real.exp (-(s₀ j*q₀)) = (b j)^q := by
    unfold y
    have h := stripWeightCoeff_norm_rpow (hb j) hq₀ z (by rw [hz]; simp; positivity) (r₀ := s₀ j) (r₁ := s₁ j) (e₀ := q/q₀) (e₁ := q/q₁)
    simpa only [hz,sub_zero,one_mul,zero_mul,add_zero,div_mul_cancel₀ _ hq₀.ne'] using h
  have hX₁ (z : ℂ) (hz : z.re = 1) (i : I) :
      ‖x z i‖^p₁ * Real.exp (-(r₁ i*p₁)) = (a i)^p := by
    unfold x
    have h := stripWeightCoeff_norm_rpow (ha i) hp₁ z (by rw [hz]; simp; positivity) (r₀ := r₀ i) (r₁ := r₁ i) (e₀ := p/p₀) (e₁ := p/p₁)
    simpa only [hz,sub_self,one_mul,zero_mul,zero_add,div_mul_cancel₀ _ hp₁.ne'] using h
  have hY₁ (z : ℂ) (hz : z.re = 1) (j : J) :
      ‖y z j‖^q₁ * Real.exp (-(s₁ j*q₁)) = (b j)^q := by
    unfold y
    have h := stripWeightCoeff_norm_rpow (hb j) hq₁ z (by rw [hz]; simp; positivity) (r₀ := s₀ j) (r₁ := s₁ j) (e₀ := q/q₀) (e₁ := q/q₁)
    simpa only [hz,sub_self,one_mul,zero_mul,zero_add,div_mul_cancel₀ _ hq₁.ne'] using h
  have h₀' (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {0}) : ‖F z‖ ≤ M₀ := by
    apply h₀
    · simpa only [hX₀ z hz] using haN
    · simpa only [hY₀ z hz] using hbN
  have h₁' (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {1}) : ‖F z‖ ≤ M₁ := by
    apply h₁
    · simpa only [hX₁ z hz] using haN
    · simpa only [hY₁ z hz] using hbN
  have hθ : (θ:ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := ⟨by simpa using hθ₀,by simpa using hθ₁⟩
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hθ
    ⟨hd.differentiableOn,hd.continuous.continuousOn⟩ hB h₀' h₁'
  simpa only [F,x,y,stripWeightCoeff_atReal (ha _) hpθ,stripWeightCoeff_atReal (hb _) hqθ,Complex.ofReal_re] using h


noncomputable def scalarPhase (z : ℂ) : ℂ := if z = 0 then 1 else z/(‖z‖:ℂ)

theorem scalarPhase_norm (z : ℂ) : ‖scalarPhase z‖ = 1 := by
  by_cases h : z = 0
  · rw [scalarPhase,ite_eq_left h,norm_one]
  · rw [scalarPhase,ite_eq_right h,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.2 h)]

theorem scalarPhase_mul_norm (z : ℂ) : scalarPhase z*(‖z‖:ℂ) = z := by
  by_cases h : z = 0
  · simp [scalarPhase,h]
  · rw [scalarPhase,ite_eq_right h,div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 h)]

theorem finite_weighted_bilinear_interpolation_complex {I J : Type*} [Fintype I] [Fintype J]
    (T : I → J → ℂ) (w : I → ℝ) (v : J → ℝ) (r₀ r₁ : I → ℝ) (s₀ s₁ : J → ℝ)
    {p p₀ p₁ q q₀ q₁ θ M₀ M₁ : ℝ}
    (hp : 0 < p) (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hq : 0 < q) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hpθ : (1-θ)*(p/p₀)+θ*(p/p₁)=1) (hqθ : (1-θ)*(q/q₀)+θ*(q/q₁)=1)
    (h₀ : ∀ x : I → ℂ, ∀ y : J → ℂ,
      (∑ i,w i*(‖x i‖^p₀ * Real.exp (-(r₀ i*p₀)))) ≤ 1 → (∑ j,v j*(‖y j‖^q₀ * Real.exp (-(s₀ j*q₀)))) ≤ 1 →
      ‖∑ i,∑ j,T i j*x i*y j‖ ≤ M₀)
    (h₁ : ∀ x : I → ℂ, ∀ y : J → ℂ,
      (∑ i,w i*(‖x i‖^p₁ * Real.exp (-(r₁ i*p₁)))) ≤ 1 → (∑ j,v j*(‖y j‖^q₁ * Real.exp (-(s₁ j*q₁)))) ≤ 1 →
      ‖∑ i,∑ j,T i j*x i*y j‖ ≤ M₁)
    (a : I → ℂ) (b : J → ℂ)
    (haN : (∑ i,w i*‖a i‖^p) ≤ 1) (hbN : (∑ j,v j*‖b j‖^q) ≤ 1) :
    ‖∑ i,∑ j,T i j*(a i*(Real.exp ((1-θ)*r₀ i+θ*r₁ i):ℂ))*
      (b j*(Real.exp ((1-θ)*s₀ j+θ*s₁ j):ℂ))‖ ≤ M₀^(1-θ)*M₁^θ := by
  let T' := fun i j => T i j*scalarPhase (a i)*scalarPhase (b j)
  have he (x : I → ℂ) (y : J → ℂ) :
      (∑ i,∑ j,T' i j*x i*y j) = ∑ i,∑ j,T i j*(scalarPhase (a i)*x i)*(scalarPhase (b j)*y j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [T']
    ring
  have h₀' (x : I → ℂ) (y : J → ℂ) (hx : (∑ i,w i*(‖x i‖^p₀ * Real.exp (-(r₀ i*p₀)))) ≤ 1)
      (hy : (∑ j,v j*(‖y j‖^q₀ * Real.exp (-(s₀ j*q₀)))) ≤ 1) : ‖∑ i,∑ j,T' i j*x i*y j‖ ≤ M₀ := by
    rw [he]
    apply h₀
    · simpa only [norm_mul,scalarPhase_norm,one_mul] using hx
    · simpa only [norm_mul,scalarPhase_norm,one_mul] using hy
  have h₁' (x : I → ℂ) (y : J → ℂ) (hx : (∑ i,w i*(‖x i‖^p₁ * Real.exp (-(r₁ i*p₁)))) ≤ 1)
      (hy : (∑ j,v j*(‖y j‖^q₁ * Real.exp (-(s₁ j*q₁)))) ≤ 1) : ‖∑ i,∑ j,T' i j*x i*y j‖ ≤ M₁ := by
    rw [he]
    apply h₁
    · simpa only [norm_mul,scalarPhase_norm,one_mul] using hx
    · simpa only [norm_mul,scalarPhase_norm,one_mul] using hy
  have h := finite_weighted_bilinear_interpolation T' w v r₀ r₁ s₀ s₁ hp hp₀ hp₁ hq hq₀ hq₁ hθ₀ hθ₁ hpθ hqθ h₀' h₁'
    (fun i => ‖a i‖) (fun j => ‖b j‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) haN hbN
  rw [he] at h
  simp only [Complex.ofReal_mul,← mul_assoc,scalarPhase_mul_norm] at h ⊢
  exact h


end Bost.Lafforgue
