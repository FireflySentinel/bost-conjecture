module

public import Bost.Lafforgue.Poincare.EquivariantKernelLinear

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

abbrev KernelFamily (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (R : ℝ) :=
  ∀ k : Fin (Module.finrank ℝ V+1), (Ball V R × Ball V R) →ᵇ Alt V k

noncomputable def kernelFamilyRaw (R : ℝ) (hR : 0 < R) (F : KernelFamily V R) (x : V) : TForm V := fun k y =>
  if hk : k < Module.finrank ℝ V+1 then F ⟨k,hk⟩ (ballRetract R hR x,ballRetract R hR y) else 0

omit [MeasurableSpace V] [BorelSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem kernelFamilyRaw_continuous (R : ℝ) (hR : 0 < R) (F : KernelFamily V R) (k : ℕ) :
    Continuous fun q : V × V => kernelFamilyRaw R hR F q.1 k q.2 := by
  by_cases hk : k < Module.finrank ℝ V+1
  · simpa only [kernelFamilyRaw,dite_eq_left hk,Function.comp_def] using (F ⟨k,hk⟩).continuous.comp
      (((ballRetract R hR).continuous.comp continuous_fst).prodMk ((ballRetract R hR).continuous.comp continuous_snd))
  · simp only [kernelFamilyRaw,dite_eq_right hk]; exact continuous_const

omit [MeasurableSpace V] [BorelSpace V] in
theorem kernelFamilyRaw_add (R : ℝ) (hR : 0 < R) (F G : KernelFamily V R) :
    kernelFamilyRaw R hR (F+G) = kernelFamilyRaw R hR F + kernelFamilyRaw R hR G := by
  funext x k y
  by_cases hk : k < Module.finrank ℝ V+1 <;> simp [kernelFamilyRaw,hk]

omit [MeasurableSpace V] [BorelSpace V] in
theorem kernelFamilyRaw_smul (R : ℝ) (hR : 0 < R) (a : ℂ) (F : KernelFamily V R) :
    kernelFamilyRaw R hR (a • F) = a • kernelFamilyRaw R hR F := by
  funext x k y
  by_cases hk : k < Module.finrank ℝ V+1
  · simp [kernelFamilyRaw,hk]
  · simp only [kernelFamilyRaw,dite_eq_right hk,Pi.smul_apply]
    exact (smul_zero (A := Alt V k) a).symm

omit [MeasurableSpace V] [BorelSpace V] in
theorem kernelFamilyRaw_bound (R : ℝ) (hR : 0 < R) (F : KernelFamily V R) (x y : V) :
    C.schNrm (kernelFamilyRaw R hR F x) y ≤ (Module.finrank ℝ V+1 : ℝ≥0∞)*‖F‖ₑ := by
  have hb (k : ℕ) (hk : k ∈ Finset.range (Module.finrank ℝ V+1)) :
      ‖((kernelFamilyRaw R hR F x) k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ ≤ ‖F‖ₑ := by
    have hk' := Finset.mem_range.1 hk
    rw [kernelFamilyRaw,dite_eq_left hk']
    calc _ ≤ ‖F ⟨k,hk'⟩ (ballRetract R hR x,ballRetract R hR y)‖ₑ * ‖((C.frame y).symm : V →L[ℝ] V)‖ₑ^k := sch_enorm_compCLM_le _ _
      _ ≤ ‖F ⟨k,hk'⟩ (ballRetract R hR x,ballRetract R hR y)‖ₑ * 1 := by
        gcongr
        apply pow_le_one₀ zero_le 
        rw [← ofReal_norm,← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (C.norm_frame_symm_le y)
      _ ≤ ‖F‖ₑ := by
        rw [mul_one,← ofReal_norm,← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (norm_le_pi_norm _ _))
  unfold schNrm
  calc _ ≤ ∑ _k ∈ Finset.range (Module.finrank ℝ V+1), ‖F‖ₑ := Finset.sum_le_sum hb
    _ = _ := by simp [nsmul_eq_mul]

omit [MeasurableSpace V] [BorelSpace V] in
theorem kernelFamilyRaw_bounded (R : ℝ) (hR : 0 < R) (F : KernelFamily V R) : C.BoundedBase (kernelFamilyRaw R hR F) :=
  ⟨_,ENNReal.mul_ne_top (by simp) enorm_ne_top,C.kernelFamilyRaw_bound R hR F⟩

noncomputable def kernelFamilyOutput (R R' : ℝ) (hR' : 0 < R') (F : KernelFamily V R') : V → Lam V :=
  restrictRaw R (C.frmT (C.KlocFrom (kernelFamilyRaw R' hR' F)))

theorem kernelFamilyOutput_measurable (R R' : ℝ) (hR' : 0 < R') (F : KernelFamily V R') :
    StronglyMeasurable (C.kernelFamilyOutput R R' hR' F) :=
  (C.sch_sm_frmT (C.KlocFrom_measurable _ (fun k => (kernelFamilyRaw_continuous R' hR' F k).stronglyMeasurable))).indicator measurableSet_closedBall

theorem kernelFamilyOutput_bound (R R' : ℝ) (hR' : 0 < R') : ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ (F : KernelFamily V R') (y : V),
    ‖C.kernelFamilyOutput R R' hR' F y‖ₑ ≤ (Metric.closedBall (0:V) R).indicator (fun _ => D*‖F‖ₑ) y := by
  obtain ⟨D,hD,hDb⟩ := C.KlocFrom_local_bound R
  let N := (Module.finrank ℝ V+1 : ℝ≥0∞)
  refine ⟨D*N,ENNReal.mul_ne_top hD (by simp [N]),fun F y => ?_⟩
  by_cases hy : ‖y‖ ≤ R
  · rw [kernelFamilyOutput,restrictRaw_in _ hy,indicator_of_mem (mem_closedBall_zero_iff.2 hy)]
    exact (hDb (kernelFamilyRaw R' hR' F) (N*‖F‖ₑ) (fun x _ z _ => C.kernelFamilyRaw_bound R' hR' F x z) y hy).trans_eq (by ring)
  · rw [kernelFamilyOutput,restrictRaw_out _ (lt_of_not_ge hy), indicator_of_notMem (fun h => hy (mem_closedBall_zero_iff.1 h))]
    exact le_of_eq (show ‖(0:Lam V)‖ₑ = 0 from enorm_zero)

theorem kernelFamilyOutput_norm_bound (s : ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p ≠ ∞) (R R' : ℝ) (hR' : 0 < R') :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ F : KernelFamily V R',
      eLpNorm (fun y => wt s y • C.kernelFamilyOutput R R' hR' F y) p C.vol ≤ D*‖F‖ₑ := by
  obtain ⟨A,hA,hAb⟩ := C.kernelFamilyOutput_bound R R' hR'
  let B : ℝ≥0∞ := ENNReal.ofReal (Real.exp (|s| * R))
  let W := (C.vol (Metric.closedBall (0:V) R))^(1/p.toReal)
  have hW : W ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (C.sch_vol_closedBall_ne_top R)
  refine ⟨B*A*W,ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) hW,fun F => ?_⟩
  have hm : AEStronglyMeasurable (fun y => wt s y • C.kernelFamilyOutput R R' hR' F y) C.vol :=
    (sch_continuous_wt s).aestronglyMeasurable.smul (C.kernelFamilyOutput_measurable R R' hR' F).aestronglyMeasurable
  have hb (y : V) : ‖wt s y • C.kernelFamilyOutput R R' hR' F y‖ₑ ≤ (Metric.closedBall (0:V) R).indicator (fun _ => B*A*‖F‖ₑ) y := by
    rw [sch_enorm_wt_smul]
    by_cases hy : y ∈ Metric.closedBall (0:V) R
    · rw [indicator_of_mem hy]
      have h := hAb F y
      rw [indicator_of_mem hy] at h
      have hw : ENNReal.ofReal (wt s y) ≤ B := by
        apply ENNReal.ofReal_le_ofReal
        unfold wt
        apply Real.exp_le_exp.2
        have h1 := mul_le_mul_of_nonneg_right (neg_le_abs s) (norm_nonneg y)
        have h2 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) (abs_nonneg s)
        linarith
      exact (mul_le_mul' hw h).trans_eq (by ring)
    · rw [indicator_of_notMem hy]
      have h := hAb F y
      rw [indicator_of_notMem hy] at h
      exact (mul_le_mul_right h _).trans_eq (mul_zero _)
  calc _ ≤ eLpNorm ((Metric.closedBall (0:V) R).indicator (fun _ => B*A*‖F‖ₑ)) p C.vol :=
      eLpNorm_mono_enorm hm (fun y => (hb y).trans_eq (enorm_eq_self _).symm)
    _ = _ := by rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet (zero_lt_one.trans_le hp).ne' hpt,enorm_eq_self]; dsimp [W]; ring

theorem kernelFamilyOutput_memLp {s : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (R R' : ℝ) (hR' : 0 < R') (F : KernelFamily V R') :
    MemLp (fun y => wt s y • C.kernelFamilyOutput R R' hR' F y) p C.vol := by
  obtain ⟨D,hD,hDb⟩ := C.kernelFamilyOutput_norm_bound s p hp hpt R R' hR'
  exact (hDb F).trans_lt (ENNReal.mul_lt_top hD.lt_top enorm_lt_top)

theorem kernelFamilyOutput_add (R R' : ℝ) (hR' : 0 < R') (F G : KernelFamily V R') :
    C.kernelFamilyOutput R R' hR' (F+G) =ᵐ[C.vol] C.kernelFamilyOutput R R' hR' F + C.kernelFamilyOutput R R' hR' G := by
  rw [kernelFamilyOutput,kernelFamilyRaw_add]
  filter_upwards [C.KlocFrom_add_ae (kernelFamilyRaw R' hR' F) (kernelFamilyRaw R' hR' G)
    (fun k => (kernelFamilyRaw_continuous R' hR' F k).stronglyMeasurable) (fun k => (kernelFamilyRaw_continuous R' hR' G k).stronglyMeasurable)
    (C.kernelFamilyRaw_bounded R' hR' F) (C.kernelFamilyRaw_bounded R' hR' G)] with y hy
  by_cases h : ‖y‖ ≤ R
  · simp only [kernelFamilyOutput,restrictRaw_in _ h,Pi.add_apply]
    change C.frmT (C.KlocFrom (kernelFamilyRaw R' hR' F + kernelFamilyRaw R' hR' G)) y =
      (C.frmT (C.KlocFrom (kernelFamilyRaw R' hR' F)) + C.frmT (C.KlocFrom (kernelFamilyRaw R' hR' G))) y
    rw [← C.pt_frmT_add]
    ext k v
    simp only [frmT,frm,PiLp.toLp_apply,Pi.add_apply,hy]
  · simp only [kernelFamilyOutput,restrictRaw_out _ (lt_of_not_ge h),Pi.add_apply,add_zero]

theorem kernelFamilyOutput_smul (R R' : ℝ) (hR' : 0 < R') (a : ℂ) (F : KernelFamily V R') :
    C.kernelFamilyOutput R R' hR' (a • F) = a • C.kernelFamilyOutput R R' hR' F := by
  simp only [kernelFamilyOutput,kernelFamilyRaw_smul,C.KlocFrom_smul,C.pt_frmT_smul]
  funext y
  by_cases h : ‖y‖ ≤ R
  · simp [restrictRaw_in _ h]
  · simp [restrictRaw_out _ (lt_of_not_ge h)]

set_option backward.isDefEq.respectTransparency false in
noncomputable def kernelFamilyLin {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (R R' : ℝ) (hR' : 0 < R') :
    KernelFamily V R' →ₗ[ℂ] C.wLp s p where
  toFun F := ⟨C.ambOf (C.kernelFamilyOutput R R' hR' F), C.p336_ambOf_mem_of_memLp (C.kernelFamilyOutput_memLp Fact.out hpt R R' hR' F)⟩
  map_add' F G := by
    apply Subtype.ext
    change C.ambOf (C.kernelFamilyOutput R R' hR' (F+G)) = C.ambOf (C.kernelFamilyOutput R R' hR' F) + C.ambOf (C.kernelFamilyOutput R R' hR' G)
    rw [← C.pt_ambOf_add (C.kernelFamilyOutput_measurable R R' hR' F).aestronglyMeasurable
      (C.kernelFamilyOutput_measurable R R' hR' G).aestronglyMeasurable]
    exact C.pt_ambOf_congr (C.kernelFamilyOutput_measurable R R' hR' (F+G)).aestronglyMeasurable (C.kernelFamilyOutput_add R R' hR' F G)
  map_smul' a F := by
    apply Subtype.ext
    change C.ambOf (C.kernelFamilyOutput R R' hR' (a • F)) = a • C.ambOf (C.kernelFamilyOutput R R' hR' F)
    rw [C.kernelFamilyOutput_smul R R' hR' a F,C.pt_ambOf_smul a (C.kernelFamilyOutput_measurable R R' hR' F).aestronglyMeasurable]

set_option backward.isDefEq.respectTransparency false in
noncomputable def kernelFamilyOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (R R' : ℝ) (hR' : 0 < R') :
    KernelFamily V R' →L[ℂ] C.wLp s p :=
  (C.kernelFamilyLin hpt R R' hR').mkContinuousOfExistsBound (by
    obtain ⟨D,hD,hDb⟩ := C.kernelFamilyOutput_norm_bound s p Fact.out hpt R R' hR'
    refine ⟨D.toReal,fun F => ?_⟩
    rw [C.norm_wLp]
    change (eLpNorm (fun y => wt s y • (C.ambOf (C.kernelFamilyOutput R R' hR' F) : V → Lam V) y) p C.vol).toReal ≤ _
    rw [eLpNorm_congr_ae ((C.pt_coe_ambOf (C.kernelFamilyOutput_measurable R R' hR' F).aestronglyMeasurable).mono fun y hy => by rw [hy])]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hD enorm_ne_top) (hDb F)).trans_eq
      (by rw [ENNReal.toReal_mul,toReal_enorm]))

theorem kernelFamilyOp_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (R R' : ℝ) (hR' : 0 < R') (F : KernelFamily V R') :
    ((C.kernelFamilyOp (s := s) hpt R R' hR' F : C.Amb) : V → Lam V) =ᵐ[C.vol] C.kernelFamilyOutput R R' hR' F :=
  C.pt_coe_ambOf (C.kernelFamilyOutput_measurable R R' hR' F).aestronglyMeasurable

end Chart

end Bost.Lafforgue
