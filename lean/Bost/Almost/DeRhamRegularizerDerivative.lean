module

public import Bost.Almost.DeRhamFieldDensity
public import Bost.Lafforgue.Poincare.EquivariantConvDerivGraph

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem local_integral_norm_bound_finite (K : Set (ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, 1 ≤ z.2 ∧ z.2 ≠ ∞) (R r : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ∀ f : V → Lam V,
      MemLp (fun A => wt z.1 A • f A) z.2 C.vol → ∀ y : V, ‖y‖ ≤ R →
      ∫ w in {w | C.dist y w ≤ r}, ‖f w‖ ∂C.vol ≤
        M * (eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol).toReal := by
  obtain ⟨S,hS⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  let B : ℝ≥0∞ := ENNReal.ofReal (Real.exp (S * (R + |r|))) * max 1 (C.vol {w | ‖w‖ ≤ R + |r|})
  have hB : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (max_lt ENNReal.one_lt_top (C.vol_normBall_ne_top _).lt_top).ne
  refine ⟨B.toReal, ENNReal.toReal_nonneg, fun z hz f hf y hy => ?_⟩
  have h := C.ofReal_integral_norm_le_of_memLp_wt (hKr z hz).1 (hKr z hz).2
    (by simpa [Real.norm_eq_abs] using hS z hz) hf (B := {w | C.dist y w ≤ r}) (R := R + |r|)
    (fun w hw => by
      have h1 := C.dist_triangle 0 y w
      rw [C.dist_zero_left, C.dist_zero_left] at h1
      show ‖w‖ ≤ R + |r|
      linarith [show C.dist y w ≤ r from hw, le_abs_self r])
  have h' : ENNReal.ofReal (∫ w in {w | C.dist y w ≤ r}, ‖f w‖ ∂C.vol) ≤
      B * eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol := by simpa [B,mul_assoc] using h
  exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hB hf.eLpNorm_ne_top)).1 h' |>.trans_eq
    (ENNReal.toReal_mul)

theorem unfrm_integral_norm_bound_finite {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (k : ℕ) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : C.wLp s p,
      ∫ z in Metric.closedBall (0 : V) R, ‖C.unfrm (f : C.Amb) k z‖ ∂volume ≤ M * ‖f‖ := by
  obtain ⟨D,hD,hDb⟩ := C.unfrm_norm_on_ball k R
  obtain ⟨L,hL,hLb⟩ := C.local_integral_norm_bound_finite {(s,p)} isCompact_singleton
    (fun z hz' => by rw [Set.mem_singleton_iff.1 hz']; exact ⟨Fact.out,hpt⟩) 0 R
  refine ⟨D*L, by positivity, fun f => ?_⟩
  have hf := C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2
  have hi := hf.integrableOn_isCompact (isCompact_closedBall (0 : V) R)
  have hu := C.integrableOn_unfrm_ball hf k R
  have he : {z : V | C.dist 0 z ≤ R} = Metric.closedBall (0 : V) R := by
    ext _
    simp [C.dist_zero_left]
  calc _ ≤ ∫ z in Metric.closedBall (0 : V) R, ‖C.unfrm (f : C.Amb) k z‖ ∂C.vol :=
      integral_mono_measure (Measure.restrict_mono_measure C.volume_le_vol _) (.of_forall fun _ => norm_nonneg _) hu.norm
    _ ≤ ∫ z in Metric.closedBall (0 : V) R, D * ‖(f : C.Amb) z‖ ∂C.vol := by
      apply integral_mono_ae hu.norm (hi.norm.const_mul D)
      change ∀ᵐ z ∂C.vol.restrict (Metric.closedBall (0 : V) R), ‖C.unfrm (f : C.Amb) k z‖ ≤ D * ‖(f : C.Amb) z‖
      rw [ae_restrict_iff' measurableSet_closedBall]
      exact .of_forall fun z hz => hDb _ z (mem_closedBall_zero_iff.1 hz)
    _ = D * ∫ z in Metric.closedBall (0 : V) R, ‖(f : C.Amb) z‖ ∂C.vol := integral_const_mul _ _
    _ ≤ D * (L * ‖f‖) := by
      apply mul_le_mul_of_nonneg_left _ hD
      rw [C.norm_wLp s p f, ← he]
      exact hLb (s,p) rfl (f : C.Amb) f.2 0 (by simp)
    _ = _ := by ring

theorem smoothConv_d_ball_bound_finite {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (φ : ContDiffBump (0:V)) (R : ℝ) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : C.wLp s p) x, ‖x‖ ≤ R →
      ‖(smoothConv φ (C.unfrm (f : C.Amb))).d k x‖ ≤ D*‖f‖ := by
  cases k with
  | zero =>
    exact ⟨0,le_rfl,fun f x hx => by simp [TForm.d]⟩
  | succ k =>
    obtain ⟨A,hA,hAb⟩ := normalizedBump_conv_fderiv_bound (E := Alt V k) φ
    obtain ⟨B,hB,hBb⟩ := C.unfrm_integral_norm_bound_finite hpt k (R+φ.rOut)
    refine ⟨((k:ℝ)+1)*A*B,by positivity,fun f x hx => ?_⟩
    let u := C.unfrm (f : C.Amb) k
    have hf := C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2
    have hu := C.locallyIntegrable_unfrm hf k
    have h := hAb u x R hu hx
    change ‖ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (smoothConv φ (C.unfrm (f : C.Amb)) k) x)‖ ≤ _
    calc _ ≤ ((k:ℝ)+1) * ‖fderiv ℝ (smoothConv φ (C.unfrm (f : C.Amb)) k) x‖ := ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _
      _ ≤ ((k:ℝ)+1)*(A*∫ y in Metric.closedBall (0:V) (R+φ.rOut), ‖C.unfrm (f : C.Amb) k y‖ ∂volume) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ ((k:ℝ)+1)*(A*(B*‖f‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBb f) hA) (by positivity)
      _ = _ := by ring

theorem frmT_smoothConv_d_ball_bound_finite {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (φ : ContDiffBump (0:V)) (R : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : C.wLp s p) x, ‖x‖ ≤ R →
      ‖C.frmT (smoothConv φ (C.unfrm (f : C.Amb))).d x‖ ≤ D*‖f‖ := by
  choose A hA hAb using C.smoothConv_d_ball_bound_finite hpt φ R
  choose B hB hBb using fun k : ℕ => exists_toFib_bound (V := V) k
  refine ⟨∑ k : Fin (Module.finrank ℝ V+1), B k * A k,
    Finset.sum_nonneg fun k _ => mul_nonneg (hB k) (hA k),fun f x hx => ?_⟩
  calc _ ≤ ∑ k : Fin (Module.finrank ℝ V+1), ‖C.frm ((smoothConv φ (C.unfrm (f : C.Amb))).d k) x‖ :=
    sch_norm_piLp_le_sum _
    _ ≤ ∑ k : Fin (Module.finrank ℝ V+1), (B k*A k)*‖f‖ := by
      apply Finset.sum_le_sum
      intro k _
      let u := (smoothConv φ (C.unfrm (f : C.Amb))).d k x
      let L := ((C.frame x).symm : V →L[ℝ] V)
      change ‖toFib V k (u.compContinuousLinearMap L)‖ ≤ _
      calc _ ≤ B k * ‖u.compContinuousLinearMap L‖ := hBb k _
        _ ≤ B k*(‖u‖*‖L‖^(k:ℕ)) := by
          apply mul_le_mul_of_nonneg_left _ (hB k)
          simpa only [Fintype.card_fin] using ContinuousAlternatingMap.norm_compContinuousLinearMap_le u L
        _ ≤ B k*(‖u‖*1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (C.norm_frame_symm_le x)) (norm_nonneg _)) (hB k)
        _ ≤ (B k*A k)*‖f‖ := by rw [mul_one,mul_assoc]; exact mul_le_mul_of_nonneg_left (hAb k f x hx) (hB k)
    _ = _ := by rw [Finset.sum_mul]

theorem cutConvDerivRaw_bound_finite {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : C.wLp s p,
      MemLp (fun x => wt s x • C.cutConvDerivRaw m φ (f : C.Amb) x) p C.vol ∧
      (eLpNorm (fun x => wt s x • C.cutConvDerivRaw m φ (f : C.Amb) x) p C.vol).toReal ≤ D * ‖f‖ := by
  obtain ⟨D,hD,hDb⟩ := C.frmT_smoothConv_d_ball_bound_finite hpt φ R
  let K := Metric.closedBall (0 : V) R
  let A := C.vol K ^ p.toReal⁻¹
  let W := Real.exp (|s| * max 0 R)
  have hA : A ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (isCompact_closedBall (0:V) R).measure_lt_top.ne
  refine ⟨A.toReal*(W*D),by positivity,fun f => ?_⟩
  let u := fun x => wt s x • C.cutConvDerivRaw m φ (f : C.Amb) x
  have hsupp : Function.support u ⊆ K := by
    intro x hx
    by_contra h
    have hR : R < ‖x‖ := lt_of_not_ge (fun hr => h (mem_closedBall_zero_iff.mpr hr))
    apply hx
    simp [u,cutConvDerivRaw,hm0 x hR]
  have hb (x : V) : ‖u x‖ ≤ W*D*‖f‖ := by
    by_cases hx : ‖x‖ ≤ R
    · have hw : ‖wt s x‖ ≤ W := by
        rw [wt,Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        rw [← neg_mul]
        exact (mul_le_mul_of_nonneg_right (neg_le_abs s) (norm_nonneg x)).trans
          (mul_le_mul_of_nonneg_left (hx.trans (le_max_right _ _)) (abs_nonneg _))
      have hu : ‖C.cutConvDerivRaw m φ (f : C.Amb) x‖ ≤ D*‖f‖ := by
        rw [cutConvDerivRaw,norm_smul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hmb x)).trans (hDb f x hx)
      calc
        _ ≤ W*(D*‖f‖) := (norm_smul _ _).le.trans
          (mul_le_mul hw hu (norm_nonneg _) (Real.exp_pos _).le)
        _ = _ := by ring
    · simp only [u,cutConvDerivRaw,hm0 x (lt_of_not_ge hx),Complex.ofReal_zero,zero_smul,smul_zero,norm_zero]
      positivity
  have hmeas := ((pt_continuous_wt s).smul (C.cutConvDerivRaw_continuous hm φ
    (C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2))).aestronglyMeasurable (μ := C.vol)
  have hnorm := C.pt_eLpNorm_le_bound (p := p) hmeas hsupp hb
  have hfin : A*ENNReal.ofReal (W*D*‖f‖) ≠ ∞ :=
    ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top
  refine ⟨hnorm.trans_lt hfin.lt_top,(ENNReal.toReal_mono hfin hnorm).trans_eq ?_⟩
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  ring

noncomputable def cutConvDerivLin_finite {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V)) : C.wLp s p →ₗ[ℂ] C.wLp s p where
  toFun f := ⟨C.ambOf (C.cutConvDerivRaw m φ (f : C.Amb)),C.p336_ambOf_mem_of_memLp
    ((Classical.choose_spec (C.cutConvDerivRaw_bound_finite hpt hm hmb hm0 φ)).2 f).1⟩
  map_add' f g := by
    apply Subtype.ext
    have hf := C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2
    have hg := C.locallyIntegrable_of_memLp_wt Fact.out hpt g.2
    change C.ambOf (C.cutConvDerivRaw m φ (↑(f+g) : C.Amb)) =
      C.ambOf (C.cutConvDerivRaw m φ (f : C.Amb)) + C.ambOf (C.cutConvDerivRaw m φ (g : C.Amb))
    rw [← C.pt_ambOf_add (C.cutConvDerivRaw_continuous hm φ hf).aestronglyMeasurable
      (C.cutConvDerivRaw_continuous hm φ hg).aestronglyMeasurable]
    unfold cutConvDerivRaw
    rw [Submodule.coe_add,C.smoothConv_unfrm_congr φ (AEEqFun.coeFn_add (f : C.Amb) (g : C.Amb)),
      C.smoothConv_unfrm_add φ hf hg,TForm.d_add (smoothConv_smooth φ (C.locallyIntegrable_unfrm hf))
      (smoothConv_smooth φ (C.locallyIntegrable_unfrm hg)),C.pt_frmT_add]
    congr 1
    funext x
    simp only [Pi.add_apply,smul_add]
  map_smul' c f := by
    apply Subtype.ext
    have hf := C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2
    change C.ambOf (C.cutConvDerivRaw m φ (↑(c • f) : C.Amb)) = c • C.ambOf (C.cutConvDerivRaw m φ (f : C.Amb))
    rw [← C.pt_ambOf_smul c (C.cutConvDerivRaw_continuous hm φ hf).aestronglyMeasurable]
    unfold cutConvDerivRaw
    rw [Submodule.coe_smul,C.smoothConv_unfrm_congr φ (AEEqFun.coeFn_smul c (f : C.Amb)),
      C.smoothConv_unfrm_smul,TForm.d_csmul (smoothConv_smooth φ (C.locallyIntegrable_unfrm hf)),C.pt_frmT_smul]
    congr 1
    funext x
    rw [Pi.smul_apply,Pi.smul_apply,smul_comm]

def cutConvDerivOp_finite {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V)) : C.wLp s p →L[ℂ] C.wLp s p :=
  let h := C.cutConvDerivRaw_bound_finite (s := s) hpt hm hmb hm0 φ
  (C.cutConvDerivLin_finite hpt hm hmb hm0 φ).mkContinuous h.choose (fun f => by
    rw [C.norm_wLp]
    have he := C.pt_coe_ambOf (C.cutConvDerivRaw_continuous hm φ
      (C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2)).aestronglyMeasurable
    change (eLpNorm (fun x => wt s x • (C.ambOf (C.cutConvDerivRaw m φ (f : C.Amb))) x) p C.vol).toReal ≤ _
    rw [eLpNorm_congr_ae (he.mono fun x hx => congrArg (fun u : Lam V => wt s x • u) hx)]
    exact (h.choose_spec.2 f).2)

theorem cutConvDerivOp_finite_amb {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V)) (f : C.wLp s p) :
    (C.cutConvDerivOp_finite hpt hm hmb hm0 φ f : C.Amb) =
      C.ambOf (C.cutConvDerivRaw m φ (f : C.Amb)) := rfl

theorem cutConvDerivOp_finite_test {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (ω : TForm V) (hω : ω.IsTest) (f : C.wLp s p) (hf : (f : C.Amb) = C.ambOf (C.frmT ω)) :
    (C.cutConvDerivOp_finite hpt hm hmb hm0 φ f : C.Amb) = C.ambOf (C.frmT (TForm.smulFun m (smoothConv φ ω.d))) := by
  have hco := C.pt_coe_ambOf (C.pt_isTest_continuous ω hω).aestronglyMeasurable
  rw [← hf] at hco
  rw [C.cutConvDerivOp_finite_amb]
  unfold cutConvDerivRaw
  rw [C.smoothConv_unfrm_congr φ hco,C.unfrm_frmT,smoothConv_d φ hω]
  congr 1
  funext x
  rw [C.frmT_smulFun]

end Chart

end Bost.Lafforgue
