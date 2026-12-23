module

public import Bost.Lafforgue.Poincare.EquivariantGraphDefect

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_rhoP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rhoP (V := V)) :=
  ((contDiff_norm_sq ℝ).add contDiff_const).sqrt (fun x => by positivity)

omit [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_weightDelta (g : Q) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.weightDelta g) := by
  have he : C.rhoCenter (g • (0 : V)) = rhoP ∘ fun x : V => g⁻¹ • x := funext (C.rhoCenter_eq g)
  unfold weightDelta
  rw [he]
  exact (contDiff_rhoP.comp (C.contDiff_smul g⁻¹)).sub contDiff_rhoP

noncomputable def realWeightRatio (α : ℝ) (g : Q) (x : V) : ℝ := Real.exp (α*C.weightDelta g x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem realWeightRatio_smooth (α : ℝ) (g : Q) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.realWeightRatio α g) :=
  (contDiff_const.mul (C.contDiff_weightDelta g)).exp

noncomputable def weightRatioM (α : ℝ) (g : Q) : ℝ := Real.exp (|α| * (‖g • (0 : V)‖+1))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [TopologicalSpace Q] in
theorem weightRatioM_nonneg (α : ℝ) (g : Q) : 0 ≤ weightRatioM (V := V) α g := (Real.exp_pos _).le

omit [MeasurableSpace V] [BorelSpace V] in
theorem realWeightRatio_bound (α : ℝ) (g : Q) (x : V) : |C.realWeightRatio α g x| ≤ weightRatioM (V := V) α g := by
  simpa only [weightRatio,Complex.norm_real,Real.norm_eq_abs,realWeightRatio,weightRatioM] using C.weightRatio_bound |α| ‖g • (0 : V)‖ α g x le_rfl le_rfl

noncomputable def weightRatioD (α : ℝ) (g : Q) : ℝ := |α| * weightRatioM (V := V) α g * 2

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [TopologicalSpace Q] in
theorem weightRatioD_nonneg (α : ℝ) (g : Q) : 0 ≤ weightRatioD (V := V) α g := by unfold weightRatioD; positivity [weightRatioM_nonneg (V := V) α g]

omit [MeasurableSpace V] [BorelSpace V] in
theorem realWeightRatio_deriv_bound (α : ℝ) (g : Q) (x : V) :
    ‖(fderiv ℝ (C.realWeightRatio α g) x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ weightRatioD (V := V) α g := by
  change ‖(fderiv ℝ (fun z => Real.exp (α*C.weightDelta g z)) x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ _
  rw [C.weightRatio_real_fderiv,ContinuousLinearMap.smul_comp,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  have h := C.realWeightRatio_bound α g x
  rw [realWeightRatio,abs_of_pos (Real.exp_pos _)] at h
  unfold weightRatioD
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (C.weightDelta_frame_fderiv_bound g x) (norm_nonneg _)
    (mul_nonneg (abs_nonneg _) (weightRatioM_nonneg (V := V) α g))

omit [MeasurableSpace V] [BorelSpace V] in
theorem realWeightRatio_deriv_far (α : ℝ) (g : Q) : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y, R < ‖y‖ →
    ‖(fderiv ℝ (C.realWeightRatio α g) y).comp ((C.frame y).symm : V →L[ℝ] V)‖ ≤ ε := by
  intro ε hε
  obtain ⟨R,hR⟩ := C.weightRatio_real_fderiv_far |α| ‖g • (0 : V)‖ ε hε
  exact ⟨R,fun y hy => hR α g y le_rfl hy.le le_rfl⟩

noncomputable def hatWeightOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (α : ℝ) (g : Q) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  C.hatScalarMulOp (C.realWeightRatio α g) (C.realWeightRatio_smooth α g).continuous
    (weightRatioM_nonneg (V := V) α g) (C.realWeightRatio_bound α g)

noncomputable def hatWeightDefect {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  C.hatMultiplierDefect hz (C.realWeightRatio α g) (C.realWeightRatio_smooth α g)
    (weightRatioM_nonneg (V := V) α g) (weightRatioD_nonneg (V := V) α g) (C.realWeightRatio_bound α g) (C.realWeightRatio_deriv_bound α g)

theorem hatWeight_graph {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    CommutatorOn (C.Ehat s p) (C.hatWeightOp α g) (C.hatWeightDefect hz α g) :=
  C.hatScalarMul_graph hz (C.realWeightRatio α g) (C.realWeightRatio_smooth α g)
    (weightRatioM_nonneg (V := V) α g) (weightRatioD_nonneg (V := V) α g) (C.realWeightRatio_bound α g) (C.realWeightRatio_deriv_bound α g)

theorem hatWeightOp_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (α : ℝ) (g : Q) (x : ℂ × C.wLp s p) :
    (C.hatWeightOp α g x).1 = x.1 ∧ (((C.hatWeightOp α g x).2 : C.Amb) : V → Lam V) =ᵐ[C.vol] fun y => C.weightRatio α g y • (x.2 : C.Amb) y := by
  refine ⟨rfl,?_⟩
  exact C.scalarMulOp_coe (C.realWeightRatio α g) (C.realWeightRatio_smooth α g).continuous
    (weightRatioM_nonneg (V := V) α g) (C.realWeightRatio_bound α g) x.2

theorem hatWeightOp_inv {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (α : ℝ) (g : Q) (x : ℂ × C.wLp s p) :
    C.hatWeightOp (-α) g (C.hatWeightOp α g x) = x := by
  refine Prod.ext rfl (Subtype.ext (AEEqFun.ext ?_))
  filter_upwards [(C.hatWeightOp_coe α g x).2,(C.hatWeightOp_coe (-α) g (C.hatWeightOp α g x)).2] with y h1 h2
  rw [h2,h1,smul_smul,C.weightRatio_mul_neg,one_smul]

end Chart

end Bost.Lafforgue
