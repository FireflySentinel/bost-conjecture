module

public import Bost.Almost.DeRhamECompactAll
public import Bost.Almost.DeRhamGroupWedge
public import Bost.Almost.DeRhamCorrectionUniform
public import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

theorem compact_product_left_of_cutoffs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (M J : X →L[ℂ] X) (L : ℝ → X →L[ℂ] X)
    (hK : ∀ R, IsCompactOperator (L R*J)) (hsmall : ∀ ε > 0, ∃ R, ‖M-M*L R‖ ≤ ε) :
    IsCompactOperator (M*J) := by
  let A : Set (X →L[ℂ] X) := {T | IsCompactOperator T}
  have hA : IsClosed A := isClosed_setOfPred_isCompactOperator
  apply hA.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε/(2*(‖J‖+1))
  obtain ⟨R,hR⟩ := hsmall δ (by dsimp [δ]; positivity)
  refine ⟨M*(L R*J),(hK R).clm_comp M,?_⟩
  rw [dist_eq_norm,← mul_assoc,← sub_mul]
  refine (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right hR (norm_nonneg _)).trans_lt ?_)
  dsimp [δ]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg J]

theorem compact_product_right_of_cutoffs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (M J : X →L[ℂ] X) (L : ℝ → X →L[ℂ] X)
    (hK : ∀ R, IsCompactOperator (J*L R)) (hsmall : ∀ ε > 0, ∃ R, ‖M-L R*M‖ ≤ ε) :
    IsCompactOperator (J*M) := by
  let A : Set (X →L[ℂ] X) := {T | IsCompactOperator T}
  have hA : IsClosed A := isClosed_setOfPred_isCompactOperator
  apply hA.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε/(2*(‖J‖+1))
  obtain ⟨R,hR⟩ := hsmall δ (by dsimp [δ]; positivity)
  refine ⟨(J*L R)*M,(hK R).comp_clm M,?_⟩
  rw [dist_eq_norm,mul_assoc,← mul_sub]
  refine (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans_lt ?_)
  dsimp [δ]
  rw [mul_comm ‖J‖,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg J]

set_option backward.isDefEq.respectTransparency false in
theorem pointField_compact_local_left {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (J : C.wLp s p →L[ℂ] C.wLp s p)
    (hlocal : ∀ R, IsCompactOperator ((C.restrictWOp R).comp J))
    (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P) {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ y, R < ‖y‖ → ‖P y‖ ≤ ε) :
    IsCompactOperator ((C.pointFieldOp P hP hB hPb).comp J) :=
  compact_product_left_of_cutoffs (C.pointFieldOp P hP hB hPb) J C.restrictWOp hlocal
    (fun ε hε => by
      let R := (hfar ε hε).choose
      have hR := (hfar ε hε).choose_spec
      exact ⟨R,C.pointFieldOp_small_far (s := s) (p := p) P hP hB hPb R ε hε.le hR⟩)

set_option backward.isDefEq.respectTransparency false in
theorem pointField_compact_local_right {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (J : C.wLp s p →L[ℂ] C.wLp s p)
    (hlocal : ∀ R, IsCompactOperator (J.comp (C.restrictWOp R)))
    (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P) {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ y, R < ‖y‖ → ‖P y‖ ≤ ε) :
    IsCompactOperator (J.comp (C.pointFieldOp P hP hB hPb)) :=
  compact_product_right_of_cutoffs (C.pointFieldOp P hP hB hPb) J C.restrictWOp hlocal
    (fun ε hε => by
      let R := (hfar ε hε).choose
      have hR := (hfar ε hε).choose_spec
      have h := C.pointFieldOp_small_far (s := s) (p := p) P hP hB hPb R ε hε.le hR
      have he := C.pointFieldOp_comm_restrict (s := s) (p := p) P hP hB hPb R
      exact ⟨R,(congrArg (fun U : C.wLp s p →L[ℂ] C.wLp s p => ‖C.pointFieldOp P hP hB hPb-U‖) he.symm).le.trans h⟩)

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def deltaWedgeOp (g : Q) : C.wLp s p →L[ℂ] C.wLp s p :=
  C.wedgeMulOp (fderiv ℝ (C.weightDelta g)) (C.continuous_fderiv_weightDelta g)
    zero_le_two (C.weightDelta_frame_fderiv_bound g)

omit [MeasurableSpace V] [BorelSpace V] in
theorem deltaWedgeField_far (g : Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ R, ∀ y, R < ‖y‖ → ‖C.wedgeField (fderiv ℝ (C.weightDelta g)) y‖ ≤ ε := by
  let K := C.rhoWedgeBound
  have hK := C.rhoWedgeBound_nonneg
  let δ := ε/(K+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨R,hR⟩ := C.weightDelta_frame_fderiv_far ‖g • (0:V)‖ δ hδ
  refine ⟨R,fun y hy => ((Classical.choose_spec C.wedgeField_bound).2 _ y).trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (hR g y hy.le le_rfl) hK
  refine h.trans ?_
  dsimp [δ,K]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem deltaWedge_K_compact (hp₁ : 1 < p) (hp : p ≠ ∞) (g : Q) :
    IsCompactOperator (↑(C.deltaWedgeOp (s := s) (p := p) g*C.KOp (s := s) hp) : C.wLp s p → C.wLp s p) :=
  C.pointField_compact_local_left (C.KOp (s := s) hp) (C.KOp_local_compact_all hp₁ hp)
    _ (C.wedgeField_continuous (C.continuous_fderiv_weightDelta g)) _ _ (C.deltaWedgeField_far g)

theorem K_deltaWedge_compact (hp₁ : 1 < p) (hp : p ≠ ∞) (g : Q) :
    IsCompactOperator (↑(C.KOp (s := s) hp*C.deltaWedgeOp (s := s) (p := p) g) : C.wLp s p → C.wLp s p) :=
  C.pointField_compact_local_right (C.KOp (s := s) hp) (C.KOp_input_compact_all hp₁ hp)
    _ (C.wedgeField_continuous (C.continuous_fderiv_weightDelta g)) _ _ (C.deltaWedgeField_far g)

theorem deltaWedge_E_compact (hp₁ : 1 < p) (hp : p ≠ ∞) (g : Q) :
    IsCompactOperator (↑(C.deltaWedgeOp (s := s) (p := p) g*C.EOp (s := s) hp) : C.wLp s p → C.wLp s p) :=
  C.pointField_compact_local_left (C.EOp (s := s) hp) (C.EOp_local_compact_all hp₁ hp)
    _ (C.wedgeField_continuous (C.continuous_fderiv_weightDelta g)) _ _ (C.deltaWedgeField_far g)

theorem E_deltaWedge_compact (hp₁ : 1 < p) (hp : p ≠ ∞) (g : Q) :
    IsCompactOperator (↑(C.EOp (s := s) hp*C.deltaWedgeOp (s := s) (p := p) g) : C.wLp s p → C.wLp s p) :=
  C.pointField_compact_local_right (C.EOp (s := s) hp) (C.EOp_input_compact_all hp₁ hp)
    _ (C.wedgeField_continuous (C.continuous_fderiv_weightDelta g)) _ _ (C.deltaWedgeField_far g)

theorem chartAct_coe (g : Q) (f : C.wLp s p) :
    ((C.chartAct s p g f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.actRaw g (f : C.Amb) := C.pt_coe_actAmb g f.val

theorem rawOp_group (T : C.wLp s p →L[ℂ] C.wLp s p) (R : (V → Lam V) → V → Lam V)
    (hT : ∀ f, ((T f : C.Amb) : V → Lam V) =ᵐ[C.vol] R (f : C.Amb))
    (hR : ∀ f g, f =ᵐ[C.vol] g → R f = R g)
    (hcomm : ∀ g f, C.actRaw g (R f) = R (C.actRaw g f)) (g : Q) :
    C.chartAct s p g * T = T * C.chartAct s p g := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply AEEqFun.ext
  have h₁ := (C.chartAct_coe g (T f)).trans (C.pt_actRaw_congr g (hT f))
  have h₂ := hT (C.chartAct s p g f)
  have h₃ : C.actRaw g (R (f : C.Amb)) =ᵐ[C.vol] R (C.actRaw g (f : C.Amb)) := Eventually.of_forall (congrFun (hcomm g (f : C.Amb)))
  have h₄ : R (C.chartAct s p g f : C.Amb) =ᵐ[C.vol] R (C.actRaw g (f : C.Amb)) := Eventually.of_forall (congrFun (hR _ _ (C.chartAct_coe g f)))
  exact h₁.trans (h₃.trans (h₄.symm.trans h₂.symm))

theorem chartAct_K_comm (hp : p ≠ ∞) (g : Q) :
    C.chartAct s p g*C.KOp hp = C.KOp (s := s) hp*C.chartAct s p g :=
  C.rawOp_group (C.KOp (s := s) hp) C.Kraw (C.KOp_coe hp) (fun _ _ h => C.Kraw_congr_ae h) C.actRaw_Kraw g

theorem chartAct_E_comm (hp : p ≠ ∞) (g : Q) :
    C.chartAct s p g*C.EOp hp = C.EOp (s := s) hp*C.chartAct s p g :=
  C.rawOp_group (C.EOp (s := s) hp) C.Eraw (C.EOp_coe hp) (fun _ _ h => C.Eraw_congr_ae h) C.actRaw_Eraw g

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedge_delta_pointwise (g : Q) (x : V) (u : V → Lam V) :
    C.wedgeRaw (fun y => (fderiv ℝ rhoP (g⁻¹ • y)).comp (fderiv ℝ (fun z : V => g⁻¹ • z) y)) u x =
      C.wedgeField (fderiv ℝ rhoP) x (u x)+C.wedgeField (fderiv ℝ (C.weightDelta g)) x (u x) := by
  let β' (y : V) := (fderiv ℝ rhoP (g⁻¹ • y)).comp (fderiv ℝ (fun z : V => g⁻¹ • z) y)
  change _ = _
  rw [← C.wedgeField_apply β' x,show fderiv ℝ (C.weightDelta g) = β'-fderiv ℝ rhoP from C.fderiv_weightDelta_pullback g,C.wedgeField_sub]
  change C.wedgeField β' x (u x) = C.wedgeField (fderiv ℝ rhoP) x (u x)+(C.wedgeField β' x (u x)-C.wedgeField (fderiv ℝ rhoP) x (u x))
  abel

end Bost.Lafforgue.Chart
