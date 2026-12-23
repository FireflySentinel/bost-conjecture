module

public import Bost.Lafforgue.Poincare.ActionFib
public import Bost.Lafforgue.Poincare.ActionBase
public import Bost.Lafforgue.Poincare.Geom

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def pt_L (g : Q) (A : V) : V →L[ℝ] V :=
  (C.frame (g⁻¹ • A) : V →L[ℝ] V).comp
    ((fderiv ℝ (fun B : V => g⁻¹ • B) A).comp ((C.frame A).symm : V →L[ℝ] V))

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_norm_L (g : Q) (A v : V) : ‖C.pt_L g A v‖ = ‖v‖ :=
  C.norm_frame_fderiv_smul g⁻¹ A v

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_continuous_L (g : Q) : Continuous (C.pt_L g) := by
  have h1 : Continuous fun A : V => (C.frame (g⁻¹ • A) : V →L[ℝ] V) :=
    C.contDiff_frame.continuous.comp (C.contDiff_smul g⁻¹).continuous
  have h2 : Continuous fun A : V => fderiv ℝ (fun B : V => g⁻¹ • B) A :=
    (C.contDiff_smul g⁻¹).continuous_fderiv (by simp)
  have h3 : Continuous fun A : V => ((C.frame A).symm : V →L[ℝ] V) :=
    C.contDiff_frame_symm.continuous
  exact h1.clm_comp (h2.clm_comp h3)

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_actRaw_eq (g : Q) (f : V → Lam V) (A : V) :
    C.actRaw g f A = pt_trL (C.pt_L g A) (f (g⁻¹ • A)) := by
  change WithLp.toLp 2 (fun k : Fin (Module.finrank ℝ V + 1) =>
      C.frm (TForm.act g (C.unfrm f) k) A) =
    WithLp.toLp 2 (fun k => pt_trF (C.pt_L g A) (WithLp.ofLp (f (g⁻¹ • A)) k))
  congr 1
  funext k
  simp only [frm, TForm.act, TForm.pullback, unfrm, k.isLt, ↓reduceDIte, pt_trF, Fin.eta]
  congr 1

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_actRaw_add (g : Q) (f f' : V → Lam V) :
    C.actRaw g (f + f') = C.actRaw g f + C.actRaw g f' := by
  funext A
  simp only [Pi.add_apply, C.pt_actRaw_eq, pt_trL_add]

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_actRaw_smul (g : Q) (c : ℂ) (f : V → Lam V) :
    C.actRaw g (c • f) = c • C.actRaw g f := by
  funext A
  simp only [Pi.smul_apply, C.pt_actRaw_eq, pt_trL_smul]

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_norm_actRaw (g : Q) (f : V → Lam V) (A : V) :
    ‖C.actRaw g f A‖ = ‖f (g⁻¹ • A)‖ := by
  rw [C.pt_actRaw_eq, pt_norm_trL _ (C.pt_norm_L g A)]

theorem pt_actRaw_congr (g : Q) {f f' : V → Lam V} (h : f =ᵐ[C.vol] f') :
    C.actRaw g f =ᵐ[C.vol] C.actRaw g f' := by
  have h2 : (f ∘ fun A => g⁻¹ • A) =ᵐ[C.vol] (f' ∘ fun A => g⁻¹ • A) :=
    (C.measurePreserving_smul g⁻¹).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [h2] with A hA
  simp only [Function.comp_apply] at hA
  rw [C.pt_actRaw_eq, C.pt_actRaw_eq, hA]

theorem pt_aesm_actRaw (g : Q) {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol) :
    AEStronglyMeasurable (C.actRaw g f) C.vol := by
  have h1 : AEStronglyMeasurable (f ∘ fun A => g⁻¹ • A) C.vol :=
    hf.comp_measurePreserving (C.measurePreserving_smul g⁻¹)
  have h2 : AEStronglyMeasurable (fun A => (C.pt_L g A, (f ∘ fun A => g⁻¹ • A) A)) C.vol :=
    (C.pt_continuous_L g).aestronglyMeasurable.prodMk h1
  have h3 := pt_continuous_trL.comp_aestronglyMeasurable h2
  refine h3.congr (Filter.Eventually.of_forall fun A => ?_)
  simp only [Function.comp_apply, C.pt_actRaw_eq]

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_dist_inv (g : Q) (A : V) : C.dist (g • (0 : V)) A = ‖g⁻¹ • A‖ := by
  rw [← C.dist_zero_left, ← C.dist_smul g 0 (g⁻¹ • A), smul_inv_smul]

omit [MeasurableSpace V] [BorelSpace V] in
include C in
theorem pt_norm_le (g : Q) (A : V) : ‖A‖ ≤ ‖g • (0 : V)‖ + ‖g⁻¹ • A‖ := by
  rw [← C.dist_zero_left A, ← C.dist_zero_left (g • (0 : V)), ← C.pt_dist_inv]
  exact C.dist_triangle _ _ _

include C in
omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_norm_le' (g : Q) (A : V) : ‖g⁻¹ • A‖ ≤ ‖g • (0 : V)‖ + ‖A‖ := by
  rw [← C.pt_dist_inv, ← C.dist_zero_left A, ← C.dist_zero_left (g • (0 : V)),
    C.dist_comm 0 (g • (0 : V))]
  exact C.dist_triangle _ _ _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem pt_norm_wt (s : ℝ) (A : V) : ‖wt s A‖ = wt s A :=
  Real.norm_of_nonneg (Real.exp_pos _).le

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem pt_continuous_wt (s : ℝ) : Continuous fun A : V => wt s A := by
  unfold wt
  fun_prop

include C in
omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_wt_le (s : ℝ) (g : Q) (A : V) :
    wt s A ≤ Real.exp (|s| * ‖g • (0 : V)‖) * wt s (g⁻¹ • A) := by
  unfold wt
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 := C.pt_norm_le g A
  have h2 := C.pt_norm_le' g A
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    nlinarith
  · rw [abs_of_neg hs]
    nlinarith

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_bound (s : ℝ) (g : Q) (f : V → Lam V) (A : V) :
    ‖wt s A • C.actRaw g f A‖ ≤ Real.exp (|s| * ‖g • (0 : V)‖) *
      ‖((fun B => wt s B • f B) ∘ fun B => g⁻¹ • B) A‖ := by
  simp only [Function.comp_apply, norm_smul, C.pt_norm_actRaw, pt_norm_wt]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (C.pt_wt_le s g A) (norm_nonneg _)

theorem pt_coe_actAmb (g : Q) (u : C.Amb) :
    ((C.actAmb g u : C.Amb) : V → Lam V) =ᵐ[C.vol] C.actRaw g (u : V → Lam V) :=
  C.pt_coe_ambOf (C.pt_aesm_actRaw g u.aestronglyMeasurable)

theorem pt_aesm_wt_actRaw (s : ℝ) (g : Q) (u : C.Amb) :
    AEStronglyMeasurable (fun A => wt s A • C.actRaw g (u : V → Lam V) A) C.vol :=
  (pt_continuous_wt s).aestronglyMeasurable.smul (C.pt_aesm_actRaw g u.aestronglyMeasurable)

theorem pt_memLp_actRaw {s : ℝ} {p : ℝ≥0∞} (g : Q) (u : C.Amb)
    (hu : MemLp (fun A => wt s A • (u : V → Lam V) A) p C.vol) :
    MemLp (fun A => wt s A • C.actRaw g (u : V → Lam V) A) p C.vol := by
  have h1 : MemLp ((fun B => wt s B • (u : V → Lam V) B) ∘ fun B => g⁻¹ • B) p C.vol :=
    hu.comp_measurePreserving (C.measurePreserving_smul g⁻¹)
  exact h1.of_le_mul (C.pt_aesm_wt_actRaw s g u) (Filter.Eventually.of_forall (C.pt_bound s g _))

theorem pt_actAmb_mem {s : ℝ} {p : ℝ≥0∞} (g : Q) (u : C.Amb) (hu : u ∈ C.wLp s p) :
    C.actAmb g u ∈ C.wLp s p := by
  rw [C.pt_mem_wLp_iff] at hu ⊢
  refine MemLp.ae_eq ?_ (C.pt_memLp_actRaw g u hu)
  filter_upwards [C.pt_coe_actAmb g u] with A hA
  rw [hA]

theorem pt_eLpNorm_actAmb_le {s : ℝ} {p : ℝ≥0∞} (g : Q) (u : C.Amb)
    (hu : AEStronglyMeasurable (fun A => wt s A • (u : V → Lam V) A) C.vol) :
    eLpNorm (fun A => wt s A • ((C.actAmb g u : C.Amb) : V → Lam V) A) p C.vol ≤
      ENNReal.ofReal (Real.exp (|s| * ‖g • (0 : V)‖)) *
        eLpNorm (fun A => wt s A • (u : V → Lam V) A) p C.vol := by
  have he : (fun A => wt s A • ((C.actAmb g u : C.Amb) : V → Lam V) A) =ᵐ[C.vol]
      fun A => wt s A • C.actRaw g (u : V → Lam V) A := by
    filter_upwards [C.pt_coe_actAmb g u] with A hA
    rw [hA]
  rw [eLpNorm_congr_ae he, ← eLpNorm_comp_measurePreserving hu (C.measurePreserving_smul g⁻¹)]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (C.pt_aesm_wt_actRaw s g u)
    (Filter.Eventually.of_forall (C.pt_bound s g _)) p

theorem pt_actAmb_add (g : Q) (u v : C.Amb) :
    C.actAmb g (u + v) = C.actAmb g u + C.actAmb g v := by
  have hu := C.pt_aesm_actRaw g u.aestronglyMeasurable
  have hv := C.pt_aesm_actRaw g v.aestronglyMeasurable
  rw [actAmb, actAmb, actAmb, ← C.pt_ambOf_add hu hv]
  refine C.pt_ambOf_congr (C.pt_aesm_actRaw g (u + v).aestronglyMeasurable) ?_
  filter_upwards [C.pt_actRaw_congr g (AEEqFun.coeFn_add u v)] with A hA
  rw [hA, C.pt_actRaw_add]

theorem pt_actAmb_smul (g : Q) (c : ℂ) (u : C.Amb) :
    C.actAmb g (c • u) = c • C.actAmb g u := by
  have hu := C.pt_aesm_actRaw g u.aestronglyMeasurable
  rw [actAmb, actAmb, ← C.pt_ambOf_smul c hu]
  refine C.pt_ambOf_congr (C.pt_aesm_actRaw g (c • u).aestronglyMeasurable) ?_
  filter_upwards [C.pt_actRaw_congr g (AEEqFun.coeFn_smul c u)] with A hA
  rw [hA, C.pt_actRaw_smul]

end Chart

end Bost.Lafforgue
