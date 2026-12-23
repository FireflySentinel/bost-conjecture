module

public import Bost.Lafforgue.Geometry.Instance

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob
open NormedSpace Set Filter Topology Bost.Lafforgue.Geometry

namespace Bost.Lafforgue.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem frob_inner_eq_trace (A B : Matrix ι ι ℝ) : inner ℝ A B = Matrix.trace (Aᵀ * B) := by
  rw [frob_inner_def, Matrix.trace, Finset.sum_comm]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

theorem trace_conj {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (X : Matrix ι ι ℝ) :
    Matrix.trace (O * X * Oᵀ) = Matrix.trace X := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem inner_frameL_self {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (W : Matrix ι ι ℝ) :
    inner ℝ A (frameL A W) = inner ℝ A W := by
  obtain ⟨O, a, h1, h2, hAO, -⟩ := eq_orthogonal_diag hA
  rw [frob_inner_eq_trace, frob_inner_eq_trace, hA, hAO, frameL_spectral h1 h2]
  conv_rhs => rw [← conj_conj h2 W]
  rw [conj_mul_conj' h1, conj_mul_conj' h1, trace_conj h1, trace_conj h1]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.of_apply, sub_self,
    shc_zero, one_mul]

theorem polar_exp_zero {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : polar (exp A) 0 = 1 := by
  rw [polar, act_exp_zero hA, NormedSpace.exp_zero, Matrix.mul_one, exp_neg_mul_exp]

theorem polar_mul {g h A : Matrix ι ι ℝ} (hg : IsUnit g) (hh : IsUnit h) (hA : Aᵀ = A) :
    polar (g * h) A = polar g (act h A) * polar h A := by
  rw [polar, polar, polar, act_mul hg hh hA]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (exp (act h A)), exp_mul_exp_neg, Matrix.one_mul]

theorem abs_sqrt_sq_add_one_sub_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt (x ^ 2 + 1) - Real.sqrt (y ^ 2 + 1)| ≤ |x - y| := by
  have hp := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ x ^ 2 + 1)
  have hq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ y ^ 2 + 1)
  have hp0 := Real.sqrt_nonneg (x ^ 2 + 1)
  have hq0 := Real.sqrt_nonneg (y ^ 2 + 1)
  have hpq : x * y + 1 ≤ Real.sqrt (x ^ 2 + 1) * Real.sqrt (y ^ 2 + 1) := by
    have h1 : (x * y + 1) ^ 2 ≤ (Real.sqrt (x ^ 2 + 1) * Real.sqrt (y ^ 2 + 1)) ^ 2 := by
      rw [mul_pow, hp, hq]
      nlinarith [sq_nonneg (x - y)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1
  rw [← sq_le_sq]
  nlinarith

theorem norm_phi_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    ‖(Real.sqrt (‖a‖ ^ 2 + 1))⁻¹ • a - (Real.sqrt (‖b‖ ^ 2 + 1))⁻¹ • b‖ ≤
      2 * ‖a - b‖ / Real.sqrt (‖a‖ ^ 2 + 1) := by
  set sa := Real.sqrt (‖a‖ ^ 2 + 1) with hsa
  set sb := Real.sqrt (‖b‖ ^ 2 + 1) with hsb
  have hsa0 : 0 < sa := Real.sqrt_pos.mpr (by positivity)
  have hsb0 : 0 < sb := Real.sqrt_pos.mpr (by positivity)
  have hbsb : ‖b‖ ≤ sb := by
    have := Real.abs_le_sqrt (show ‖b‖ ^ 2 ≤ ‖b‖ ^ 2 + 1 by linarith)
    rwa [abs_of_nonneg (norm_nonneg b)] at this
  have hdiff : |sb - sa| ≤ ‖a - b‖ := by
    refine (abs_sqrt_sq_add_one_sub_le _ _ (norm_nonneg b) (norm_nonneg a)).trans ?_
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le a b
  have e : sa⁻¹ • a - sb⁻¹ • b = sa⁻¹ • (a - b) + (sa⁻¹ - sb⁻¹) • b := by
    rw [smul_sub, sub_smul]
    abel
  have h1 : ‖sa⁻¹ • (a - b)‖ = ‖a - b‖ / sa := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsa0, inv_mul_eq_div]
  have h2 : ‖(sa⁻¹ - sb⁻¹) • b‖ ≤ ‖a - b‖ / sa := by
    rw [norm_smul, Real.norm_eq_abs, show sa⁻¹ - sb⁻¹ = (sb - sa) / (sa * sb) by field_simp,
      abs_div, abs_of_pos (mul_pos hsa0 hsb0), div_mul_eq_mul_div,
      div_le_div_iff₀ (mul_pos hsa0 hsb0) hsa0]
    have := mul_le_mul hdiff hbsb (norm_nonneg b) (norm_nonneg _)
    nlinarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [h1]
  linarith [show ‖a - b‖ / sa + ‖a - b‖ / sa = 2 * ‖a - b‖ / sa by ring]

end Bost.Lafforgue.Geometry

namespace Bost.Lafforgue.SymGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : SymGroup ι}

theorem coe_sec (A : S.V) : (((S.sec A : ↥S.G) : GL ι ℝ) : Matrix ι ι ℝ) = exp (S.valL A) := rfl

theorem frameV_fderiv_sec (A v : S.V) :
    S.frameV A (fderiv ℝ (fun B : S.V => S.sec A • B) 0 v) = v := by
  have h := valL_frameV_fderiv_smul (S.sec A) 0 v
  rw [sec_smul_zero, frameV_zero, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply, map_zero, coe_sec, polar_exp_zero (valL_symm A),
    Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
  exact ext_valL h

theorem valL_smul_orth (k : ↥S.G) (hk : (((k : GL ι ℝ) : Matrix ι ι ℝ))ᵀ * (k : GL ι ℝ) = 1)
    (A : S.V) :
    S.valL (k • A) = ((k : GL ι ℝ) : Matrix ι ι ℝ) * S.valL A * (((k : GL ι ℝ) : Matrix ι ι ℝ))ᵀ :=
  act_orth hk (mul_eq_one_comm.mp hk) (valL_symm A)

theorem frameV_smul_orth (k : ↥S.G) (hk : (((k : GL ι ℝ) : Matrix ι ι ℝ))ᵀ * (k : GL ι ℝ) = 1)
    (A W : S.V) : S.frameV (k • A) (k • W) = k • S.frameV A W :=
  ext_valL (by
    rw [valL_frameV, valL_smul_orth k hk, valL_smul_orth k hk, valL_smul_orth k hk, valL_frameV,
      frameL_conj hk (mul_eq_one_comm.mp hk)])

variable (S)

noncomputable def tauV (g : ↥S.G) (A : S.V) : S.V →L[ℝ] S.V :=
  (S.frameV (g • A) : S.V →L[ℝ] S.V).comp
    ((fderiv ℝ (fun B : S.V => g • B) A).comp ((S.frameV A).symm : S.V →L[ℝ] S.V))

variable {S}

theorem tauV_apply (g : ↥S.G) (A v : S.V) :
    S.tauV g A v = S.frameV (g • A) (fderiv ℝ (fun B : S.V => g • B) A ((S.frameV A).symm v)) :=
  rfl

theorem valL_tauV (g : ↥S.G) (A v : S.V) :
    S.valL (S.tauV g A v) = polar ((g : GL ι ℝ) : Matrix ι ι ℝ) (S.valL A) * S.valL v *
      (polar ((g : GL ι ℝ) : Matrix ι ι ℝ) (S.valL A))ᵀ :=
  valL_frameV_fderiv_smul g A v

theorem norm_tauV (g : ↥S.G) (A v : S.V) : ‖S.tauV g A v‖ = ‖v‖ :=
  norm_frameV_fderiv_smul g A v

theorem tauV_mul (g h : ↥S.G) (A : S.V) : S.tauV (g * h) A = (S.tauV g (h • A)).comp (S.tauV h A) := by
  ext1 v
  refine ext_valL ?_
  rw [ContinuousLinearMap.comp_apply, valL_tauV, valL_tauV, valL_tauV, valL_smul,
    show (((g * h : ↥S.G) : GL ι ℝ) : Matrix ι ι ℝ) =
      ((g : GL ι ℝ) : Matrix ι ι ℝ) * ((h : GL ι ℝ) : Matrix ι ι ℝ) from rfl,
    polar_mul (isUnit_coe g) (isUnit_coe h) (valL_symm A), Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem continuous_polar_pair :
    Continuous fun p : ↥S.G × S.V => polar ((p.1 : GL ι ℝ) : Matrix ι ι ℝ) (S.valL p.2) := by
  have hE : Continuous (fun X : Matrix ι ι ℝ => exp X) := (contDiff_matexp (n := 0)).continuous
  have h1 : Continuous fun p : ↥S.G × S.V =>
      exp (-act ((p.1 : GL ι ℝ) : Matrix ι ι ℝ) (S.valL p.2)) := hE.comp continuous_act_pair.neg
  have h2 : Continuous fun p : ↥S.G × S.V => ((p.1 : GL ι ℝ) : Matrix ι ι ℝ) :=
    (Units.continuous_val.comp continuous_subtype_val).comp continuous_fst
  have h3 : Continuous fun p : ↥S.G × S.V => exp (S.valL p.2) :=
    hE.comp (S.valL.continuous.comp continuous_snd)
  exact (h1.mul h2).mul h3

theorem continuous_tauV : Continuous fun p : ↥S.G × S.V => S.tauV p.1 p.2 := by
  refine continuous_clm_apply.mpr fun v => ?_
  have e : (fun p : ↥S.G × S.V => S.tauV p.1 p.2 v) = fun p =>
      S.projL (polar ((p.1 : GL ι ℝ) : Matrix ι ι ℝ) (S.valL p.2) * S.valL v *
        (polar ((p.1 : GL ι ℝ) : Matrix ι ι ℝ) (S.valL p.2))ᵀ) :=
    funext fun p => by rw [← valL_tauV, projL_valL]
  rw [e]
  exact S.projL.continuous.comp
    ((continuous_polar_pair.mul continuous_const).mul continuous_polar_pair.matrix_transpose)

variable (S)

noncomputable def rhoV (A : S.V) : ℝ := Real.sqrt (‖A‖ ^ 2 + 1)

noncomputable def xiV (A : S.V) : S.V := (S.rhoV A)⁻¹ • A

variable {S}

theorem rhoV_pos (A : S.V) : 0 < S.rhoV A := Real.sqrt_pos.mpr (by positivity)

theorem contDiff_rhoV {n : WithTop ℕ∞} : ContDiff ℝ n S.rhoV :=
  ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun A => by positivity

theorem hasFDerivAt_rhoV (A : S.V) : HasFDerivAt S.rhoV (innerSL ℝ (S.xiV A)) A := by
  have h := ((hasFDerivAt_id A).norm_sq.add_const (1 : ℝ)).sqrt (by positivity)
  have e : (fun y : S.V => Real.sqrt (‖id y‖ ^ 2 + 1)) = S.rhoV := funext fun y => rfl
  rw [e] at h
  refine h.congr_fderiv ?_
  ext W
  have hr := rhoV_pos A
  simp only [rhoV] at hr
  simp [xiV, rhoV]
  ring

theorem fderiv_rhoV (A W : S.V) : fderiv ℝ S.rhoV A W = inner ℝ (S.xiV A) (S.frameV A W) := by
  rw [(hasFDerivAt_rhoV A).fderiv, innerSL_apply_apply, xiV, real_inner_smul_left,
    real_inner_smul_left, ← inner_valL A (S.frameV A W), valL_frameV,
    inner_frameL_self (valL_symm A), inner_valL]

theorem norm_xiV_sq (A : S.V) : ‖S.xiV A‖ ^ 2 = ‖A‖ ^ 2 / (‖A‖ ^ 2 + 1) := by
  rw [xiV, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, abs_of_pos (rhoV_pos A), inv_pow, rhoV,
    Real.sq_sqrt (by positivity), inv_mul_eq_div]

theorem norm_xiV_le (A : S.V) : ‖S.xiV A‖ ≤ 1 := by
  have h := norm_xiV_sq A
  have h1 : ‖S.xiV A‖ ^ 2 ≤ 1 ^ 2 := by
    rw [h, one_pow, div_le_one (by positivity)]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1

theorem continuous_xiV : Continuous S.xiV :=
  ((contDiff_rhoV (n := 0)).continuous.inv₀ fun A => (rhoV_pos A).ne').smul continuous_id

theorem frameV_symm_xiV (A : S.V) : (S.frameV A).symm (S.xiV A) = S.xiV A := by
  rw [ContinuousLinearEquiv.symm_apply_eq, xiV, map_smul, frameV_self]

theorem norm_xiV_sub_le (A B : S.V) : ‖S.xiV A - S.xiV B‖ ≤ 2 * ‖A - B‖ / S.rhoV A :=
  norm_phi_sub_le A B

theorem tauV_xiV_close (C : Set ↥S.G) (hC : IsCompact C) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ g ∈ C, ∀ A : S.V, R ≤ ‖A‖ → ‖S.tauV g A (S.xiV A) - S.xiV (g • A)‖ ≤ ε := by
  have hc0 : Continuous fun g : ↥S.G => (g, (0 : S.V)) := continuous_id.prodMk continuous_const
  have hc1 : Continuous ((fun p : ↥S.G × S.V => p.1 • p.2) ∘ fun g : ↥S.G => (g, (0 : S.V))) :=
    continuous_smulV.comp hc0
  have hc : Continuous fun g : ↥S.G => ‖g • (0 : S.V)‖ := continuous_norm.comp hc1
  obtain ⟨M, hM⟩ := (hC.image hc).isBounded.subset_closedBall 0
  have hM' : ∀ g ∈ C, ‖g • (0 : S.V)‖ ≤ |M| := fun g hg => by
    have := hM (Set.mem_image_of_mem _ hg)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_abs_self M)
  refine ⟨2 * |M| / ε + 1, fun g hg A hA => ?_⟩
  have hApos : 0 < ‖A‖ := lt_of_lt_of_le (by positivity) hA
  set g' := ((g : GL ι ℝ) : Matrix ι ι ℝ) with hg'
  set a := S.valL A with ha
  have hgu := isUnit_coe g
  have hs := valL_symm A
  set P := polar g' a with hP
  set α := vec (act g' a) (act g' 0) with hα
  set β := vec (act g' a) 0 with hβ
  have hαe : P * a * Pᵀ = -α := by
    rw [hα, vec_act hgu hs Matrix.transpose_zero,
      show vec a 0 = -a from act_exp_zero (neg_symm hs), Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hβe : act g' a = -β := by
    rw [hβ, show vec (act g' a) 0 = -act g' a from act_exp_zero (neg_symm (act_transpose _ _)),
      neg_neg]
  have hnα : ‖α‖ = ‖A‖ := by
    rw [hα, ← pdist_eq_norm_vec (act_transpose _ _), pdist_act hgu hs Matrix.transpose_zero,
      pdist_zero_right hs, norm_valL]
  have hnβ : ‖β‖ = ‖g • A‖ := by
    rw [← norm_valL (g • A), valL_smul, hβe, norm_neg]
  have hαβ : ‖α - β‖ ≤ ‖g • (0 : S.V)‖ := by
    have h := norm_vec_sub_le (B := act g' a) (act_transpose g' 0) Matrix.transpose_zero
    rw [pdist_zero_left (act_transpose g' 0)] at h
    rw [← norm_valL, valL_smul, map_zero]
    exact h
  have key : S.valL (S.tauV g A (S.xiV A) - S.xiV (g • A)) =
      (Real.sqrt (‖β‖ ^ 2 + 1))⁻¹ • β - (Real.sqrt (‖α‖ ^ 2 + 1))⁻¹ • α := by
    rw [map_sub, valL_tauV, xiV, xiV, map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul,
      hαe, valL_smul, hβe, rhoV, rhoV, ← hnα, ← hnβ, smul_neg, smul_neg]
    abel
  rw [← norm_valL, key, norm_sub_rev]
  refine (norm_phi_sub_le α β).trans ?_
  have hsq : ‖A‖ ≤ Real.sqrt (‖α‖ ^ 2 + 1) := by
    have := Real.abs_le_sqrt (show ‖A‖ ^ 2 ≤ ‖α‖ ^ 2 + 1 by rw [hnα]; linarith)
    rwa [abs_of_nonneg (norm_nonneg A)] at this
  calc 2 * ‖α - β‖ / Real.sqrt (‖α‖ ^ 2 + 1) ≤ 2 * |M| / ‖A‖ :=
        div_le_div₀ (by positivity) (by linarith [hαβ, hM' g hg]) hApos hsq
    _ ≤ ε := by
        rw [div_le_iff₀ hApos]
        have h1 : ε * (2 * |M| / ε) = 2 * |M| := by field_simp
        have := mul_le_mul_of_nonneg_left hA hε.le
        linarith

end Bost.Lafforgue.SymGroup
