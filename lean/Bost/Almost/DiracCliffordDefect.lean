module

public import Bost.Almost.DiracCliffordLocalFormula

@[expose] public noncomputable section

open Set Topology MeasureTheory LinearPMap ContinuousLinearMap Bost.Lafforgue
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "n" => Module.finrank ℝ V
local notation "b" => stdOrthonormalBasis ℝ V
local notation "FT" => (fun x : V => C.frameTransport x 0)
local notation "T" => (fun x : V => C.frameTransport 0 x)
local notation "W" => (fun i : Fin n => C.wedgeField (fun _ => innerSL ℝ (b i)) 0)
local instance cliffordDefectComplexSpace : NormedSpace ℂ H :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (n+1) => Fib V k))
local instance cliffordDefectRealSpace : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance cliffordDefectCLMReal : NormedSpace ℝ (H →L[ℂ] H) := NormedSpace.restrictScalars ℝ ℂ _

omit [MeasurableSpace V] [BorelSpace V] in
theorem framedPrincipal_graded (i : Fin n) (x : V) (a : CliffordFibre V) :
    (FT x * W i * T x - star (FT x * W i * T x)) * a.val =
      (cliffordGrade V a).val * (FT x * W i * T x - star (FT x * W i * T x)) := by
  let v := (ContinuousLinearMap.adjoint ((C.frame x).symm : V →L[ℝ] V))
    ((InnerProductSpace.toDual ℝ V).symm (innerSL ℝ (b i)))
  have he : FT x * W i * T x = extC v := (C.framedWedge_conjugate i x).trans (C.wedgeField_extC _ x)
  have h := principalClifford_graded_of_eq (FT x * W i * T x) v a he
  exact h

def localDiracPrincipal (i : Fin n) (x : V) : H →L[ℂ] H :=
  FT x * W i * T x - star (FT x * W i * T x)

def localDiracLower (x : V) : H →L[ℂ] H :=
  ∑ i : Fin n, (FT x * W i * fderiv ℝ T x (b i) -
    (C.volumeDensity x)⁻¹ • (star (T x) * fderiv ℝ (C.codiffCoefficient i) x (b i)))

omit [MeasurableSpace V] [BorelSpace V] in
private theorem localDiracPrincipal_formula (i : Fin n) (x : V) (a : H) :
    (C.volumeDensity x)⁻¹ • star (T x) (C.codiffCoefficient i x a) =
      star (FT x * W i * T x) a := by
  unfold codiffCoefficient
  rw [_root_.smul_apply,(star (T x)).map_smul_of_tower,smul_smul,inv_mul_cancel₀ (C.volumeDensity_pos x).ne',one_smul]
  rw [star_mul_clm,star_mul_clm]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
private theorem framedDiracSum (ω : testFormSubmodule (V := V)) (x : V) :
    C.frmT ω.val.d x + C.frmT (C.hilbertTestCodifferential ω).val x =
      ∑ i : Fin n, (FT x (W i (fderiv ℝ (fun y => T y (C.frmT ω.val y)) x (b i))) -
        (C.volumeDensity x)⁻¹ • star (T x) (fderiv ℝ (fun y => C.codiffCoefficient i y (C.frmT ω.val y)) x (b i))) := by
  have hf : C.frozenForm ω.val = fun y => T y (C.frmT ω.val y) := funext (C.frozenForm_eq ω.val)
  rw [← C.frozenForm_unfreeze ω.val.d x,C.frozenForm_d ω.val ω.property,hf,C.framedTestCodiff]
  rw [_root_.map_sum,_root_.map_neg,_root_.map_sum,smul_neg,Finset.smul_sum,← sub_eq_add_neg,← Finset.sum_sub_distrib]

private theorem dirac_term_algebra {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (A B G P Q : E →L[ℂ] E) (r : ℝ) (u v z : E)
    (h : r • star G (P v) = star (A*B*G) v) :
    A (B (G v + z)) - r • star G (P v+Q u) =
      (A*B*G-star (A*B*G)) v + (A*B) z-r • star G (Q u) := by
  rw [_root_.map_add,_root_.map_add,_root_.map_add,smul_add,_root_.sub_apply,h]
  simp only [mul_apply_eq_comp]
  abel

omit [MeasurableSpace V] [BorelSpace V] in
private theorem framedDiracTerm (ω : testFormSubmodule (V := V)) (x : V) (i : Fin n) :
    FT x (W i (fderiv ℝ (fun y => T y (C.frmT ω.val y)) x (b i))) -
      (C.volumeDensity x)⁻¹ • star (T x) (fderiv ℝ (fun y => C.codiffCoefficient i y (C.frmT ω.val y)) x (b i)) =
        C.localDiracPrincipal i x (fderiv ℝ (C.frmT ω.val) x (b i)) +
          ((FT x * W i * fderiv ℝ T x (b i)) - (C.volumeDensity x)⁻¹ •
            (star (T x) * fderiv ℝ (C.codiffCoefficient i) x (b i))) (C.frmT ω.val x) := by
  have hu := (C.contDiff_frmT fun k => (ω.property k).1).differentiable (by simp) x
  rw [C.frameBackward_fderiv hu,C.codiffCoefficient_fderiv i hu]
  unfold localDiracPrincipal
  have h := dirac_term_algebra (FT x) (W i) (T x) (C.codiffCoefficient i x)
    (fderiv ℝ (C.codiffCoefficient i) x (b i)) (C.volumeDensity x)⁻¹
    (C.frmT ω.val x) (fderiv ℝ (C.frmT ω.val) x (b i)) (fderiv ℝ T x (b i) (C.frmT ω.val x))
    (C.localDiracPrincipal_formula i x _)
  simpa only [_root_.sub_apply,_root_.smul_apply,mul_apply_eq_comp,add_sub_assoc] using h

omit [MeasurableSpace V] [BorelSpace V] in
theorem framedDiracFormula (ω : testFormSubmodule (V := V)) (x : V) :
    C.frmT ω.val.d x + C.frmT (C.hilbertTestCodifferential ω).val x =
      (∑ i : Fin n, C.localDiracPrincipal i x (fderiv ℝ (C.frmT ω.val) x (b i))) +
        C.localDiracLower x (C.frmT ω.val x) := by
  rw [C.framedDiracSum]
  unfold localDiracLower
  rw [sum_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => C.framedDiracTerm ω x i

section FirstOrder

variable {X E I₀ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [Fintype I₀]

def firstOrderDefect (b₀ : I₀ → X) (P : I₀ → X → E →L[ℂ] E)
    (L A B : X → E →L[ℂ] E) (x : X) : E →L[ℂ] E :=
  (∑ i, P i x * fderiv ℝ A x (b₀ i)) + L x * A x - B x * L x

private theorem firstOrder_commutator (b₀ : I₀ → X) (P : I₀ → X → E →L[ℂ] E)
    (L A B : X → E →L[ℂ] E) (x : X) (u : X → E)
    (hA : DifferentiableAt ℝ A x) (hu : DifferentiableAt ℝ u x)
    (h : ∀ i, P i x * A x = B x * P i x) :
    (∑ i, P i x (fderiv ℝ (fun y => A y (u y)) x (b₀ i))) + L x (A x (u x)) -
      B x ((∑ i, P i x (fderiv ℝ u x (b₀ i))) + L x (u x)) = firstOrderDefect b₀ P L A B x (u x) := by
  have hpoint (i : I₀) (v : E) : P i x (A x v) = B x (P i x v) := congrArg (fun M : E →L[ℂ] E => M v) (h i)
  simp_rw [field_fderiv hA hu,_root_.map_add,_root_.map_sum,hpoint]
  rw [Finset.sum_add_distrib]
  unfold firstOrderDefect
  rw [_root_.sub_apply,_root_.add_apply,sum_apply]
  change _ + _ + _ - (_ + _) = _ + _ - _
  abel

end FirstOrder

omit [MeasurableSpace V] [BorelSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem localDiracPrincipal_continuous (i : Fin n) : Continuous (C.localDiracPrincipal i) := by
  have h := (C.frameForward_smooth.continuous.mul (continuous_const (y := W i))).mul C.frameBackward_smooth.continuous
  exact h.sub ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)).continuous.comp h)

private theorem continuous_lower_aux {X K I₀ : Type*} [TopologicalSpace X] [NormedRing K]
    [NormedSpace ℝ K] [Star K] [Fintype I₀]
    (A G : X → K) (W₀ : I₀ → K) (U B : I₀ → X → K) (r : X → ℝ)
    (hA : Continuous A) (hG : Continuous fun x => star (G x))
    (hU : ∀ i, Continuous (U i)) (hB : ∀ i, Continuous (B i)) (hr : Continuous r) :
    Continuous (fun x => ∑ i : I₀, (A x * W₀ i * U i x - r x • (star (G x) * B i x))) := by
  exact continuous_finsetSum _ fun i _ => ((hA.mul continuous_const).mul (hU i)).sub (hr.smul (hG.mul (hB i)))

omit [MeasurableSpace V] [BorelSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem localDiracLower_continuous : Continuous C.localDiracLower := by
  have hT (i : Fin n) := (C.frameBackward_smooth.continuous_fderiv (by simp)).clm_apply (continuous_const (y := b i))
  have hB (i : Fin n) := ((C.codiffCoefficient_smooth i).continuous_fderiv (by simp)).clm_apply (continuous_const (y := b i))
  have hM := C.volumeDensity_smooth.continuous.inv₀ fun x => (C.volumeDensity_pos x).ne'
  exact continuous_lower_aux _ _ _ _ _ _ C.frameForward_smooth.continuous
    ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)).continuous.comp C.frameBackward_smooth.continuous) hT hB hM

section Defect

variable {X E I₀ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [Fintype I₀]

private theorem firstOrderDefect_continuous (b₀ : I₀ → X) (P : I₀ → X → E →L[ℂ] E)
    (L A B : X → E →L[ℂ] E) (hP : ∀ i, Continuous (P i)) (hL : Continuous L)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) (hB : Continuous B) :
    Continuous (firstOrderDefect b₀ P L A B) := by
  apply Continuous.sub
  · apply Continuous.add
    · exact continuous_finsetSum _ fun i _ => (hP i).mul ((hA.continuous_fderiv (by simp)).clm_apply continuous_const)
    · exact hL.mul hA.continuous
  · exact hB.mul hL

private theorem firstOrderDefect_compactSupport (b₀ : I₀ → X) (P : I₀ → X → E →L[ℂ] E)
    (L A B : X → E →L[ℂ] E) (hA : HasCompactSupport A) (hB : HasCompactSupport B) :
    HasCompactSupport (firstOrderDefect b₀ P L A B) := by
  apply (hA.union hB).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport A |>.union (isClosed_tsupport B))
  intro x hx
  by_contra h
  have hA' : x ∉ tsupport A := fun ha => h (Or.inl ha)
  have hB' : x ∉ tsupport B := fun hb => h (Or.inr hb)
  have ha : A x = 0 := Function.notMem_support.mp (fun ha => hA' (subset_tsupport A ha))
  have hb : B x = 0 := Function.notMem_support.mp (fun hb => hB' (subset_tsupport B hb))
  have hd := fderiv_of_notMem_tsupport ℝ hA'
  exact hx (by unfold firstOrderDefect; simp [ha,hb,hd])

end Defect

def localDiracDefect (A B : V → H →L[ℂ] H) (x : V) : H →L[ℂ] H :=
  firstOrderDefect b C.localDiracPrincipal C.localDiracLower A B x

omit [MeasurableSpace V] [BorelSpace V] in
theorem localDiracDefect_continuous (A B : V → H →L[ℂ] H)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) (hB : Continuous B) : Continuous (C.localDiracDefect A B) :=
  firstOrderDefect_continuous _ _ _ _ _ C.localDiracPrincipal_continuous C.localDiracLower_continuous hA hB

omit [MeasurableSpace V] [BorelSpace V] in
theorem localDiracDefect_compactSupport (A B : V → H →L[ℂ] H)
    (hA : HasCompactSupport A) (hB : HasCompactSupport B) : HasCompactSupport (C.localDiracDefect A B) :=
  firstOrderDefect_compactSupport _ _ _ _ _ hA hB

omit [MeasurableSpace V] [BorelSpace V] in
theorem localDiracDefect_formula (ω ξ : testFormSubmodule (V := V))
    (A B : V → H →L[ℂ] H) (x : V) (hA : DifferentiableAt ℝ A x)
    (hMul : C.frmT ξ.val = fun y => A y (C.frmT ω.val y))
    (h : ∀ i, C.localDiracPrincipal i x * A x = B x * C.localDiracPrincipal i x) :
    C.frmT ξ.val.d x + C.frmT (C.hilbertTestCodifferential ξ).val x -
      B x (C.frmT ω.val.d x + C.frmT (C.hilbertTestCodifferential ω).val x) =
        C.localDiracDefect A B x (C.frmT ω.val x) := by
  rw [C.framedDiracFormula ξ x,C.framedDiracFormula ω x,hMul]
  exact firstOrder_commutator _ _ _ _ _ _ _ hA ((C.contDiff_frmT fun k => (ω.property k).1).differentiable (by simp) x) h

end Bost.Lafforgue.Chart
