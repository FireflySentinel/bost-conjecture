module

public import Bost.Almost.DeRhamDualCore
public import Bost.Lafforgue.Poincare.EquivariantDualConv
public import Bost.Lafforgue.Poincare.EquivariantWedge
public import Bost.Lafforgue.Poincare.EquivariantTestKernel
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal BigOperators


namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)

local notation "dV" => Module.finrank ℝ V
local notation "e" => stdOrthonormalBasis ℝ V

local instance codiffNormedSpaceComplex : NormedSpace ℂ (Lam V) :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (dV+1) => Fib V k))
local instance codiffNormedSpaceReal : NormedSpace ℝ (Lam V) :=
  NormedSpace.restrictScalars ℝ ℂ (Lam V)
local instance codiffCLMNormedSpaceReal : NormedSpace ℝ (Lam V →L[ℂ] Lam V) :=
  NormedSpace.restrictScalars ℝ ℂ (Lam V →L[ℂ] Lam V)

def frozenForm (ω : TForm V) (x : V) : Lam V := C.frmT (fun k _ => ω k x) 0

omit [MeasurableSpace V] [BorelSpace V] in
theorem frozenForm_eq (ω : TForm V) (x : V) :
    C.frozenForm ω x = C.frameTransport 0 x (C.frmT ω x) := by
  rw [C.frameTransport_apply 0 x (C.frmT ω),C.unfrm_frmT]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem frozenForm_compact (ω : TForm V) (hω : ω.IsTest) :
    HasCompactSupport (C.frozenForm ω) := by
  refine (C.pt_isTest_hasCompactSupport ω hω).mono ?_
  intro x hx
  change C.frozenForm ω x ≠ 0 at hx
  change C.frmT ω x ≠ 0
  intro he
  exact hx (by rw [C.frozenForm_eq,he,map_zero])

private def frozenComponent (k : ℕ) : Alt V k →L[ℝ] Fib V k := by
  letI := finiteDimensional_alt (V := V) k
  exact ((toFib V k).toLinearMap.toContinuousLinearMap.restrictScalars ℝ).comp
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin k) (F := ℂ)
      ((C.frame 0).symm : V →L[ℝ] V))

omit [MeasurableSpace V] [BorelSpace V] in
private theorem frozenForm_component (ω : TForm V) (x : V) (k : Fin (dV+1)) :
    WithLp.ofLp (C.frozenForm ω x) k = C.frozenComponent k (ω k x) := rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem frozenForm_smooth (ω : TForm V) (hω : ω.IsTest) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.frozenForm ω) := by
  apply (contDiff_piLp 2).2
  intro k
  exact (C.frozenComponent k).contDiff.comp (hω k).1

omit [MeasurableSpace V] [BorelSpace V] in
private theorem frozenForm_fderiv (ω : TForm V) (hω : ω.IsTest) (x w : V) :
    fderiv ℝ (C.frozenForm ω) x w =
      C.frozenForm (fun k _ => fderiv ℝ (ω k) x w) 0 := by
  apply PiLp.ext
  intro k
  let P := (PiLp.proj (𝕜 := ℂ) 2 (fun j : Fin (dV+1) => Fib V j) k).restrictScalars ℝ
  let F := C.frozenComponent k
  have h₁ := (P.hasFDerivAt.comp x ((C.frozenForm_smooth ω hω).differentiable (by simp) x).hasFDerivAt).fderiv
  have h₂ := (F.hasFDerivAt.comp x (((hω k).1.differentiable (by simp)) x).hasFDerivAt).fderiv
  have he : P ∘ C.frozenForm ω = F ∘ ω k := funext fun z => C.frozenForm_component ω z k
  rw [he] at h₁
  have h := congrArg (fun L : V →L[ℝ] Fib V k => L w) (h₁.symm.trans h₂)
  exact h

omit [MeasurableSpace V] [BorelSpace V] in
private theorem fderiv_eq_sum (k : ℕ) (ω : V → Alt V k) (x : V) :
    fderiv ℝ ω x = ∑ i : Fin dV, (innerSL ℝ (e i)).smulRight (fderiv ℝ ω x (e i)) := by
  apply ContinuousLinearMap.ext
  intro w
  have h := congrArg (fderiv ℝ ω x) (((e).sum_repr w).symm)
  simpa only [map_sum,map_smul,sum_apply,ContinuousLinearMap.smulRight_apply,
    OrthonormalBasis.repr_apply_apply,innerSL_apply_apply] using h

omit [MeasurableSpace V] [BorelSpace V] in
private theorem d_eq_sum_wedge (ω : TForm V) (x : V) (k : ℕ) :
    ω.d (k+1) x = ∑ i : Fin dV, wedge1 (innerSL ℝ (e i)) (fderiv ℝ (ω k) x (e i)) := by
  change ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ (fderiv ℝ (ω k) x) = _
  exact (congrArg (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ) (fderiv_eq_sum k (ω k) x)).trans (map_sum _ _ _)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem frozenForm_wedge (ω : TForm V) (x : V) (β : V →L[ℝ] ℝ) :
    C.wedgeField (fun _ => β) 0 (C.frozenForm ω x) =
      C.frozenForm (TForm.wedge (fun _ => β) ω) x := by
  let η : TForm V := fun k _ => ω k x
  change C.wedgeField (fun _ => β) 0 (C.frmT η 0) = _
  rw [C.wedgeField_apply (fun _ => β) 0 (C.frmT η)]
  unfold wedgeRaw
  rw [C.unfrm_frmT]
  have h (k : ℕ) : TForm.wedge (fun _ => β) η k 0 = TForm.wedge (fun _ => β) ω k x := by
    cases k <;> rfl
  apply PiLp.ext
  intro k
  change toFib V k ((TForm.wedge (fun _ => β) η k 0).compContinuousLinearMap _) = _
  rw [h]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem frozenForm_d (ω : TForm V) (hω : ω.IsTest) (x : V) :
    C.frozenForm ω.d x = ∑ i : Fin dV,
      C.wedgeField (fun _ => innerSL ℝ (e i)) 0 (fderiv ℝ (C.frozenForm ω) x (e i)) := by
  simp only [C.frozenForm_fderiv ω hω,C.frozenForm_wedge]
  have hcomp (k : ℕ) : ω.d k x = ∑ i : Fin dV,
      TForm.wedge (fun _ => innerSL ℝ (e i)) (fun k _ => fderiv ℝ (ω k) x (e i)) k 0 := by
    cases k with
    | zero => simp only [TForm.d,TForm.wedge,Pi.zero_apply,Finset.sum_const_zero]
    | succ k => exact d_eq_sum_wedge ω x k
  apply PiLp.ext
  intro k
  let P := PiLp.proj (𝕜 := ℂ) 2 (fun j : Fin (dV+1) => Fib V j) k
  change P (C.frozenForm ω.d x) = P (∑ i : Fin dV,
    C.frozenForm (TForm.wedge (fun _ => innerSL ℝ (e i)) (fun k _ => fderiv ℝ (ω k) x (e i))) 0)
  rw [map_sum]
  simp only [P,PiLp.proj_apply,C.frozenForm_component]
  exact (congrArg (C.frozenComponent k) (hcomp k)).trans (map_sum _ _ _)

private theorem bil_integrable_smooth {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : H →L[ℝ] H →L[ℝ] ℂ) (f g : V → H) (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) : Integrable (fun x => B (f x) (g x)) volume := by
  apply Continuous.integrable_of_hasCompactSupport ((B.continuous.comp hf).clm_apply hg)
  exact hfc.mono fun x hx hz => hx (by change B (f x) (g x) = 0; rw [hz,map_zero,zero_apply])

private theorem bil_ibp_smooth {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : H →L[ℝ] H →L[ℝ] ℂ) (f g : V → H)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hfc : HasCompactSupport f) (v : V) :
    ∫ x, B (f x) (fderiv ℝ g x v) ∂volume = -∫ x, B (fderiv ℝ f x v) (g x) ∂volume := by
  refine integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (bil_integrable_smooth B _ _ ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) hg.continuous (HasCompactSupport.fderiv_apply ℝ hfc v))
    (bil_integrable_smooth B _ _ hf.continuous ((hg.continuous_fderiv (by simp)).clm_apply continuous_const) hfc)
    (bil_integrable_smooth B _ _ hf.continuous hg.continuous hfc)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

private def realFormBil : Lam V →L[ℝ] Lam V →L[ℝ] ℂ :=
  ((ContinuousLinearMap.restrictScalarsIsometry ℂ (Lam V) ℂ ℝ ℝ).toContinuousLinearMap).comp
    ((Lam.bilLinearCLM (V := V)).restrictScalars ℝ)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem realFormBil_apply (a c : Lam V) : realFormBil a c = Lam.bil V a c := rfl

def codiffField (ω : TForm V) (i : Fin dV) (x : V) : Lam V :=
  C.volumeDensity x • Lam.bilTranspose (C.wedgeField (fun _ => innerSL ℝ (e i)) 0)
    (Lam.bilTranspose (C.frameTransport x 0) (C.frmT ω x))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem smooth_clm_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] {f : V → H →L[ℂ] H} {g : V → H}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => f x (g x)) :=
  (((ContinuousLinearMap.restrictScalarsIsometry ℂ H H ℝ ℝ).toContinuousLinearMap).contDiff.comp hf).clm_apply hg

omit [MeasurableSpace V] [BorelSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem codiffField_smooth (ω : TForm V) (hω : ω.Smooth) (i : Fin dV) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.codiffField ω i) := by
  have hL := C.frameTransport_smooth.comp (contDiff_id.prodMk (contDiff_const (c := (0 : V))))
  have hT := ((Lam.bilTransposeCLM (V := V)).restrictScalars ℝ).contDiff.comp hL
  have h1 := smooth_clm_apply hT (C.contDiff_frmT hω)
  have h2 := ((Lam.bilTranspose (C.wedgeField (fun _ => innerSL ℝ (e i)) 0)).restrictScalars ℝ).contDiff.comp h1
  exact C.volumeDensity_smooth.smul h2

omit [MeasurableSpace V] [BorelSpace V] in
private theorem codiffField_compact (ω : TForm V) (hω : ω.IsTest) (i : Fin dV) :
    HasCompactSupport (C.codiffField ω i) := by
  refine (C.pt_isTest_hasCompactSupport ω hω).mono ?_
  intro x hx hz
  exact hx (by change C.volumeDensity x • _ = 0; rw [hz,map_zero,map_zero,smul_zero])

def codifferentialRaw (ω : TForm V) (x : V) : Lam V :=
  (C.volumeDensity x)⁻¹ • Lam.bilTranspose (C.frameTransport 0 x)
    (-∑ i : Fin dV, fderiv ℝ (C.codiffField ω i) x (e i))

omit [MeasurableSpace V] [BorelSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem codifferentialRaw_smooth (ω : TForm V) (hω : ω.IsTest) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.codifferentialRaw ω) := by
  have hL := C.frameTransport_smooth.comp ((contDiff_const (c := (0 : V))).prodMk contDiff_id)
  have hT := ((Lam.bilTransposeCLM (V := V)).restrictScalars ℝ).contDiff.comp hL
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => -∑ i : Fin dV, fderiv ℝ (C.codiffField ω i) x (e i)) := by
    apply ContDiff.neg
    apply ContDiff.sum
    intro i _
    exact ((C.codiffField_smooth ω (fun k => (hω k).1) i).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  exact (C.volumeDensity_smooth.inv fun x => (C.volumeDensity_pos x).ne').smul (smooth_clm_apply hT hD)

omit [MeasurableSpace V] [BorelSpace V] in
theorem codifferentialRaw_compact (ω : TForm V) (hω : ω.IsTest) :
    HasCompactSupport (C.codifferentialRaw ω) := by
  have hD : HasCompactSupport (fun x => -∑ i : Fin dV, fderiv ℝ (C.codiffField ω i) x (e i)) := by
    apply HasCompactSupport.neg
    let F := fun i (x : V) => fderiv ℝ (C.codiffField ω i) x (e i)
    have hs (S : Finset (Fin dV)) : HasCompactSupport (fun x => ∑ i ∈ S, F i x) := by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change HasCompactSupport (0 : V → Lam V)
        exact HasCompactSupport.zero
      | @insert i S hi hS =>
        simp only [Finset.sum_insert hi]
        exact (HasCompactSupport.fderiv_apply ℝ (C.codiffField_compact ω hω i) (e i)).add hS
    exact hs Finset.univ
  refine hD.mono ?_
  intro x hx hz
  exact hx (by change (-∑ i : Fin dV, fderiv ℝ (C.codiffField ω i) x (e i)) = 0 at hz; unfold codifferentialRaw; rw [hz,map_zero,smul_zero])

omit [MeasurableSpace V] [BorelSpace V] in
theorem frozenForm_unfreeze (ω : TForm V) (x : V) :
    C.frameTransport x 0 (C.frozenForm ω x) = C.frmT ω x := by
  rw [C.frozenForm_eq,← ContinuousLinearMap.comp_apply,C.frameTransport_comp,C.frameTransport_self]

omit [MeasurableSpace V] [BorelSpace V] in
private theorem codiffForm_bil (ω ξ : TForm V) (x : V) :
    C.volumeDensity x • Lam.bil V (C.codifferentialRaw ω x) (C.frmT ξ x) =
      -(∑ i : Fin dV, Lam.bil V (fderiv ℝ (C.codiffField ω i) x (e i)) (C.frozenForm ξ x)) := by
  unfold codifferentialRaw
  rw [Lam.bil_rsmul_left,Complex.real_smul,Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (C.volumeDensity_pos x).ne'),one_mul,Lam.bilTranspose_apply,← C.frozenForm_eq]
  let B : Lam V →L[ℂ] ℂ := Lam.bilLinear (C.frozenForm ξ x)
  rw [Lam.bil_comm]
  change B (-∑ i : Fin dV, fderiv ℝ (C.codiffField ω i) x (e i)) = _
  rw [map_neg,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Lam.bil_comm V _ _

omit [MeasurableSpace V] [BorelSpace V] in
private theorem frozenForm_d_bil (ω ξ : TForm V) (hξ : ξ.IsTest) (x : V) :
    C.volumeDensity x • Lam.bil V (C.frmT ω x) (C.frmT ξ.d x) =
      ∑ i : Fin dV, Lam.bil V (C.codiffField ω i x) (fderiv ℝ (C.frozenForm ξ) x (e i)) := by
  rw [← C.frozenForm_unfreeze ξ.d x,C.frozenForm_d ξ hξ]
  let B : Lam V →L[ℂ] ℂ := Lam.bilLinear (C.frmT ω x)
  change C.volumeDensity x • B (C.frameTransport x 0 (∑ i : Fin dV,
    C.wedgeField (fun _ => innerSL ℝ (e i)) 0 (fderiv ℝ (C.frozenForm ξ) x (e i)))) = _
  rw [map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold codiffField
  rw [Lam.bil_rsmul_left,Lam.bilTranspose_apply,Lam.bilTranspose_apply]
  rfl

theorem codifferentialRaw_pairing (ω ξ : TForm V) (hω : ω.IsTest) (hξ : ξ.IsTest) :
    ∫ x, Lam.bil V (C.codifferentialRaw ω x) (C.frmT ξ x) ∂C.vol =
      ∫ x, Lam.bil V (C.frmT ω x) (C.frmT ξ.d x) ∂C.vol := by
  let f (i : Fin dV) := fun x => Lam.bil V (fderiv ℝ (C.codiffField ω i) x (e i)) (C.frozenForm ξ x)
  let g (i : Fin dV) := fun x => Lam.bil V (C.codiffField ω i x) (fderiv ℝ (C.frozenForm ξ) x (e i))
  have hf (i : Fin dV) : Integrable (f i) volume :=
    bil_integrable_smooth realFormBil _ _ (((C.codiffField_smooth ω (fun k => (hω k).1) i).continuous_fderiv (by simp)).clm_apply continuous_const)
      (C.frozenForm_smooth ξ hξ).continuous (HasCompactSupport.fderiv_apply ℝ (C.codiffField_compact ω hω i) (e i))
  have hg (i : Fin dV) : Integrable (g i) volume :=
    bil_integrable_smooth realFormBil _ _ (C.codiffField_smooth ω (fun k => (hω k).1) i).continuous
      (((C.frozenForm_smooth ξ hξ).continuous_fderiv (by simp)).clm_apply continuous_const) (C.codiffField_compact ω hω i)
  have hi (i : Fin dV) : (∫ x, g i x ∂volume) = -(∫ x, f i x ∂volume) :=
    bil_ibp_smooth realFormBil _ _ (C.codiffField_smooth ω (fun k => (hω k).1) i) (C.frozenForm_smooth ξ hξ)
      (C.codiffField_compact ω hω i) (e i)
  rw [C.integral_vol_density,C.integral_vol_density]
  change ∫ x, C.volumeDensity x • Lam.bil V (C.codifferentialRaw ω x) (C.frmT ξ x) ∂volume =
    ∫ x, C.volumeDensity x • Lam.bil V (C.frmT ω x) (C.frmT ξ.d x) ∂volume
  rw [show (fun x => C.volumeDensity x • Lam.bil V (C.codifferentialRaw ω x) (C.frmT ξ x)) =
    (fun x => -∑ i, f i x) from funext (C.codiffForm_bil ω ξ)]
  rw [show (fun x => C.volumeDensity x • Lam.bil V (C.frmT ω x) (C.frmT ξ.d x)) =
    (fun x => ∑ i, g i x) from funext (C.frozenForm_d_bil ω ξ hξ)]
  rw [integral_neg,integral_finsetSum _ (fun i _ => hf i),integral_finsetSum _ (fun i _ => hg i),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (hi i).symm

def testCodifferential (ω : testFormSubmodule (V := V)) : testFormSubmodule (V := V) :=
  ⟨C.unfrm (C.codifferentialRaw ω.val), C.dense_isTest_unfrm (C.codifferentialRaw_smooth ω.val ω.property)
    (C.codifferentialRaw_compact ω.val ω.property)⟩

theorem testCodifferential_mem (ω : testFormSubmodule (V := V)) :
    (ω,C.testCodifferential ω) ∈ C.testDualCore := by
  intro ξ
  rw [C.testFormPairing_apply,C.testFormPairing_apply]
  change ∫ x, Lam.bil V (C.frmT (C.unfrm (C.codifferentialRaw ω.val)) x) (C.frmT ξ.val x) ∂C.vol =
    ∫ x, Lam.bil V (C.frmT ω.val x) (C.frmT ξ.val.d x) ∂C.vol
  rw [C.frmT_unfrm]
  exact C.codifferentialRaw_pairing ω.val ξ.val ω.property ξ.property

end Bost.Lafforgue.Chart
