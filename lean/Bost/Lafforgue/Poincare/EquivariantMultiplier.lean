module

public import Bost.Lafforgue.Poincare.EquivariantJLocal

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def pointFieldRaw (P : V → Lam V →L[ℂ] Lam V) (f : V → Lam V) : V → Lam V := fun x => P x (f x)

theorem pointField_aesm {P : V → Lam V →L[ℂ] Lam V} (hP : Continuous P) {f : V → Lam V}
    (hf : AEStronglyMeasurable f C.vol) : AEStronglyMeasurable (pointFieldRaw P f) C.vol :=
  (isBoundedBilinearMap_apply (𝕜 := ℂ) (F := Lam V)).continuous.comp_aestronglyMeasurable (hP.aestronglyMeasurable.prodMk hf)

theorem pointField_memLp {s : ℝ} {p : ℝ≥0∞} {P : V → Lam V →L[ℂ] Lam V} (hP : Continuous P)
    {B : ℝ} (_hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) {f : V → Lam V} (hf : MemLp (fun x => wt s x • f x) p C.vol) :
    MemLp (fun x => wt s x • pointFieldRaw P f x) p C.vol := by
  refine hf.of_le_mul (c := B) ((sch_continuous_wt s).aestronglyMeasurable.smul (C.pointField_aesm hP (C.aesm_of_memLp_wt hf))) (.of_forall fun y => ?_)
  change ‖wt s y • P y (f y)‖ ≤ _
  rw [norm_smul,norm_smul]
  calc _ ≤ ‖wt s y‖ * (B * ‖f y‖) := mul_le_mul_of_nonneg_left (((P y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hPb y) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

noncomputable def pointFieldLin {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) : C.wLp s p →ₗ[ℂ] C.wLp s p where
  toFun f := ⟨C.ambOf (pointFieldRaw P (f : C.Amb)), C.p336_ambOf_mem_of_memLp (C.pointField_memLp hP hB hPb f.2)⟩
  map_add' f g := by
    apply Subtype.ext
    change C.ambOf (pointFieldRaw P (↑(f+g) : C.Amb)) = C.ambOf (pointFieldRaw P (f : C.Amb)) + C.ambOf (pointFieldRaw P (g : C.Amb))
    rw [← C.pt_ambOf_add (C.pointField_aesm hP (f : C.Amb).aestronglyMeasurable) (C.pointField_aesm hP (g : C.Amb).aestronglyMeasurable)]
    apply C.pt_ambOf_congr (C.pointField_aesm hP ((f+g : C.wLp s p) : C.Amb).aestronglyMeasurable)
    rw [Submodule.coe_add]
    filter_upwards [AEEqFun.coeFn_add (f : C.Amb) (g : C.Amb)] with y hy
    change P y ((↑f + ↑g : C.Amb) y) = _
    rw [hy,Pi.add_apply,map_add]
    rfl
  map_smul' a f := by
    apply Subtype.ext
    change C.ambOf (pointFieldRaw P (↑(a • f) : C.Amb)) = a • C.ambOf (pointFieldRaw P (f : C.Amb))
    rw [← C.pt_ambOf_smul a (C.pointField_aesm hP (f : C.Amb).aestronglyMeasurable)]
    apply C.pt_ambOf_congr (C.pointField_aesm hP ((a • f : C.wLp s p) : C.Amb).aestronglyMeasurable)
    rw [Submodule.coe_smul]
    filter_upwards [AEEqFun.coeFn_smul a (f : C.Amb)] with y hy
    change P y ((a • (f : C.Amb)) y) = _
    rw [hy,Pi.smul_apply,map_smul]
    rfl

theorem pointFieldLin_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) (f : C.wLp s p) :
    ((C.pointFieldLin P hP hB hPb f : C.Amb) : V → Lam V) =ᵐ[C.vol] pointFieldRaw P (f : C.Amb) :=
  C.pt_coe_ambOf (C.pointField_aesm hP (f : C.Amb).aestronglyMeasurable)

noncomputable def pointFieldOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) : C.wLp s p →L[ℂ] C.wLp s p :=
  (C.pointFieldLin P hP hB hPb).mkContinuous B (by
    intro f
    apply C.th_norm_le_of_ae f (C.pointFieldLin P hP hB hPb f) hB
    filter_upwards [C.pointFieldLin_coe P hP hB hPb f] with y hy
    rw [hy]
    change ‖wt s y • P y ((f : C.Amb) y)‖ ≤ _
    rw [norm_smul,norm_smul]
    calc _ ≤ ‖wt s y‖ * (B * ‖(f : C.Amb) y‖) := mul_le_mul_of_nonneg_left (((P y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hPb y) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring)

theorem pointFieldOp_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) (f : C.wLp s p) :
    ((C.pointFieldOp P hP hB hPb f : C.Amb) : V → Lam V) =ᵐ[C.vol] pointFieldRaw P (f : C.Amb) :=
  C.pointFieldLin_coe P hP hB hPb f

theorem pointFieldOp_comm_restrict {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) (R : ℝ) :
    (C.pointFieldOp (s := s) (p := p) P hP hB hPb).comp (C.restrictWOp R) =
      (C.restrictWOp R).comp (C.pointFieldOp P hP hB hPb) := by
  ext f
  let A := C.pointFieldOp (s := s) (p := p) P hP hB hPb
  let v := C.restrictWOp R f
  change ((A v : C.Amb) : V → Lam V) =ᵐ[C.vol] ((C.restrictWOp R (A f) : C.Amb) : V → Lam V)
  filter_upwards [C.pointFieldOp_coe P hP hB hPb v,C.restrictWOp_coe R f,C.restrictWOp_coe R (A f),C.pointFieldOp_coe P hP hB hPb f] with y h1 h2 h3 h4
  rw [h1,h3]
  change P y ((v : C.Amb) y) = restrictRaw R ((A f : C.wLp s p) : C.Amb) y
  rw [h2]
  by_cases hy : ‖y‖ ≤ R
  · rw [restrictRaw_in _ hy,restrictRaw_in _ hy,h4]
    rfl
  · rw [restrictRaw_out _ (lt_of_not_ge hy),restrictRaw_out _ (lt_of_not_ge hy),map_zero]

theorem pointFieldOp_small_far {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) (R ε : ℝ) (hε : 0 ≤ ε) (hf : ∀ y, R < ‖y‖ → ‖P y‖ ≤ ε) :
    ‖C.pointFieldOp (s := s) (p := p) P hP hB hPb - (C.pointFieldOp P hP hB hPb).comp (C.restrictWOp R)‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro f
  let A := C.pointFieldOp (s := s) (p := p) P hP hB hPb
  let v := f-C.restrictWOp R f
  change ‖A f-A (C.restrictWOp R f)‖ ≤ _
  rw [← A.map_sub]
  apply C.th_norm_le_of_ae f (A v) hε
  filter_upwards [C.pointFieldOp_coe P hP hB hPb v,C.restrictWOp_compl_coe R f] with y hy hv
  rw [hy]
  change ‖wt s y • P y ((v : C.Amb) y)‖ ≤ _
  rw [hv,Pi.sub_apply]
  by_cases h : ‖y‖ ≤ R
  · rw [restrictRaw_in _ h,sub_self,map_zero,smul_zero]
    exact (show ‖(0:Lam V)‖ ≤ ε*‖wt s y • (f : C.Amb) y‖ from by rw [norm_zero]; positivity)
  · rw [restrictRaw_out _ (lt_of_not_ge h),sub_zero,norm_smul,norm_smul]
    calc _ ≤ ‖wt s y‖ * (ε * ‖(f : C.Amb) y‖) := mul_le_mul_of_nonneg_left (((P y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hf y (lt_of_not_ge h)) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring

end Chart

end Bost.Lafforgue
