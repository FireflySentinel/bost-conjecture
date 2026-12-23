module

public import Bost.Lafforgue.Poincare.EquivariantConvDerivBound
public import Bost.Lafforgue.Poincare.EquivariantSmoothRegularizer

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

omit [MeasurableSpace V] [BorelSpace V] in
theorem TForm.d_csmul {ω : TForm V} (hω : ω.Smooth) (c : ℂ) :
    (c • ω).d = c • ω.d := by
  funext k x
  cases k with
  | zero =>
    change (0 : Alt V 0) = c • (0 : Alt V 0)
    exact (smul_zero (A := Alt V 0) c).symm
  | succ k =>
    change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (c • ω k) x) =
      c • ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (ω k) x)
    rw [fderiv_const_smul ((hω k).differentiable (by simp) x),ContinuousAlternatingMap.alternatizeUncurryFin_smul]

namespace Chart

variable (C : Chart V Q)

theorem smoothConv_unfrm_congr (φ : ContDiffBump (0:V)) {f g : V → Lam V} (h : f =ᵐ[C.vol] g) :
    smoothConv φ (C.unfrm f) = smoothConv φ (C.unfrm g) := by
  have h' := congrArg C.unfrm (C.chartConvRaw_congr φ h)
  simpa only [chartConvRaw,C.unfrm_frmT] using h'

theorem smoothConv_unfrm_add (φ : ContDiffBump (0:V)) {f g : V → Lam V} (hf : LocallyIntegrable f C.vol)
    (hg : LocallyIntegrable g C.vol) :
    smoothConv φ (C.unfrm (f+g)) = smoothConv φ (C.unfrm f) + smoothConv φ (C.unfrm g) := by
  have h := congrArg C.unfrm (C.chartConvRaw_add φ hf hg)
  simpa only [chartConvRaw,C.pt_unfrm_add,C.unfrm_frmT] using h

theorem smoothConv_unfrm_smul (φ : ContDiffBump (0:V)) (c : ℂ) (f : V → Lam V) :
    smoothConv φ (C.unfrm (c • f)) = c • smoothConv φ (C.unfrm f) := by
  have h := congrArg C.unfrm (C.chartConvRaw_smul φ c f)
  simpa only [chartConvRaw,C.pt_unfrm_smul,C.unfrm_frmT] using h

noncomputable def cutConvDerivRaw (m : V → ℝ) (φ : ContDiffBump (0:V)) (f : V → Lam V) : V → Lam V :=
  fun x => (m x : ℂ) • C.frmT (smoothConv φ (C.unfrm f)).d x

theorem cutConvDerivRaw_continuous {m : V → ℝ} (hm : Continuous m) (φ : ContDiffBump (0:V))
    {f : V → Lam V} (hf : LocallyIntegrable f C.vol) :
    Continuous (C.cutConvDerivRaw m φ f) :=
  (Complex.continuous_ofReal.comp hm).smul (C.pt_continuous_frmT _ fun k =>
    ((smoothConv_smooth φ (C.locallyIntegrable_unfrm hf)).d k).continuous)

theorem cutConvDerivRaw_bound {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : C.wLp s p,
      MemLp (fun x => wt s x • C.cutConvDerivRaw m φ (f : C.Amb) x) p C.vol ∧
      eLpNorm (fun x => wt s x • C.cutConvDerivRaw m φ (f : C.Amb) x) p C.vol ≤
        ENNReal.ofReal D * ‖f‖ₑ * eLpNorm (wt (V := V) s) p C.vol := by
  obtain ⟨D,hD,hDb⟩ := C.frmT_smoothConv_d_ball_bound hz φ R
  refine ⟨D,hD,fun f => ?_⟩
  have hn (x : V) : ‖C.cutConvDerivRaw m φ (f : C.Amb) x‖ ≤ D*‖f‖ := by
    by_cases hx : ‖x‖ ≤ R
    · rw [cutConvDerivRaw,norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hmb x)).trans (hDb f x hx)
    · rw [cutConvDerivRaw,hm0 x (lt_of_not_ge hx),Complex.ofReal_zero,zero_smul,norm_zero]
      positivity
  have hme := ((sch_continuous_wt s).smul (C.cutConvDerivRaw_continuous hm φ
    (C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2))).aestronglyMeasurable (μ := C.vol)
  have hne (x : V) : ‖wt s x • C.cutConvDerivRaw m φ (f : C.Amb) x‖ₑ ≤
      (ENNReal.ofReal D * ‖f‖ₑ) * ENNReal.ofReal (wt s x) := by
    rw [sch_enorm_wt_smul,mul_comm (ENNReal.ofReal (wt s x)),← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hD]
    gcongr
    exact hn x
  have hb : eLpNorm (fun x => wt s x • C.cutConvDerivRaw m φ (f : C.Amb) x) p C.vol ≤
      ENNReal.ofReal D * ‖f‖ₑ * eLpNorm (wt (V := V) s) p C.vol := by
    calc _ ≤ eLpNorm (fun x => (ENNReal.ofReal D * ‖f‖ₑ) * ENNReal.ofReal (wt s x)) p C.vol :=
        eLpNorm_mono_enorm hme fun x => (hne x).trans_eq (enorm_eq_self _).symm
      _ = _ := by
        rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hz.1)]
        congr 1
        exact eLpNorm_ofReal _ (.of_forall fun x => (Real.exp_pos _).le)
  exact ⟨hb.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)
    (C.p336_memLp_wt_real hz).eLpNorm_lt_top),hb⟩

noncomputable def cutConvDerivLin {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V)) : C.wLp s p →ₗ[ℂ] C.wLp s p where
  toFun f := ⟨C.ambOf (C.cutConvDerivRaw m φ (f : C.Amb)),C.p336_ambOf_mem_of_memLp
    ((Classical.choose_spec (C.cutConvDerivRaw_bound hz hm hmb hm0 φ)).2 f).1⟩
  map_add' f g := by
    apply Subtype.ext
    have hf := C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2
    have hg := C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 g.2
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
    have hf := C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2
    change C.ambOf (C.cutConvDerivRaw m φ (↑(c • f) : C.Amb)) = c • C.ambOf (C.cutConvDerivRaw m φ (f : C.Amb))
    rw [← C.pt_ambOf_smul c (C.cutConvDerivRaw_continuous hm φ hf).aestronglyMeasurable]
    unfold cutConvDerivRaw
    rw [Submodule.coe_smul,C.smoothConv_unfrm_congr φ (AEEqFun.coeFn_smul c (f : C.Amb)),
      C.smoothConv_unfrm_smul,TForm.d_csmul (smoothConv_smooth φ (C.locallyIntegrable_unfrm hf)),C.pt_frmT_smul]
    congr 1
    funext x
    rw [Pi.smul_apply,Pi.smul_apply,smul_comm]

noncomputable def cutConvDerivOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V)) : C.wLp s p →L[ℂ] C.wLp s p :=
  (C.cutConvDerivLin hz hm hmb hm0 φ).mkContinuousOfExistsBound (by
    let D := Classical.choose (C.cutConvDerivRaw_bound hz hm hmb hm0 φ)
    let E := eLpNorm (wt (V := V) s) p C.vol
    have hD : 0 ≤ D := (Classical.choose_spec (C.cutConvDerivRaw_bound hz hm hmb hm0 φ)).1
    have hE : E ≠ ∞ := (C.p336_memLp_wt_real hz).eLpNorm_ne_top
    refine ⟨D * E.toReal,fun f => ?_⟩
    rw [C.norm_wLp]
    have he := C.pt_coe_ambOf (C.cutConvDerivRaw_continuous hm φ
      (C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2)).aestronglyMeasurable
    change (eLpNorm (fun x => wt s x • (C.ambOf (C.cutConvDerivRaw m φ (f : C.Amb))) x) p C.vol).toReal ≤ _
    rw [eLpNorm_congr_ae (he.mono fun x hx => congrArg (fun u : Lam V => wt s x • u) hx)]
    calc _ ≤ (ENNReal.ofReal D * ‖f‖ₑ * E).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) hE)
          ((Classical.choose_spec (C.cutConvDerivRaw_bound hz hm hmb hm0 φ)).2 f).2
      _ = _ := by rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hD,toReal_enorm]; ring)

theorem cutConvDerivOp_amb {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    {R : ℝ} {m : V → ℝ} (hm : Continuous m) (hmb : ∀ x, |m x| ≤ 1)
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V)) (f : C.wLp s p) :
    (C.cutConvDerivOp hz hm hmb hm0 φ f : C.Amb) = C.ambOf (C.cutConvDerivRaw m φ (f : C.Amb)) := rfl

end Chart

end Bost.Lafforgue
