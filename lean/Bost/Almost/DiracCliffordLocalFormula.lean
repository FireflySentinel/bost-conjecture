module

public import Bost.Almost.DiracCliffordTestGraph
public import Bost.Almost.DiracCliffordDifferential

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
local notation "F" => (fun x : V => C.frameTransport x 0)
local notation "T" => (fun x : V => C.frameTransport 0 x)
local notation "W" => (fun i : Fin n => C.wedgeField (fun _ => innerSL ℝ (b i)) 0)
local instance cliffordLocalComplexSpace : NormedSpace ℂ H :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (n+1) => Fib V k))
local instance cliffordLocalRealSpace : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance cliffordLocalCLMReal : NormedSpace ℝ (H →L[ℂ] H) := NormedSpace.restrictScalars ℝ ℂ _

omit [MeasurableSpace V] [BorelSpace V] in
theorem conj_transpose_star (A : H →L[ℂ] H) (u : H) :
    Lam.cj V (Lam.bilTranspose A (Lam.cj V u)) = star A u := by
  apply ext_inner_right ℂ
  intro v
  rw [← Lam.bil_eq_inner, Lam.bilTranspose_apply,Lam.bil_cj_left,star_eq_adjoint,adjoint_inner_left]

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeField_frameTransport (β : V →L[ℝ] ℝ) (x y : V) :
    C.frameTransport x y * C.wedgeField (fun _ => β) y =
      C.wedgeField (fun _ => β) x * C.frameTransport x y := by
  apply ContinuousLinearMap.ext
  intro a
  let ω : TForm V := fun k _ => C.unfrm (fun _ => a) k y
  have hω : C.frmT ω y = a := (C.frameTransport_apply y y (fun _ => a)).symm.trans (C.frameTransport_self y a)
  have hW : C.wedgeField (fun _ => β) y a = C.frmT (TForm.wedge (fun _ => β) ω) y := by
    rw [← hω,C.wedgeField_apply]
    unfold wedgeRaw
    rw [C.unfrm_frmT]
  change C.frameTransport x y (C.wedgeField (fun _ => β) y a) =
    C.wedgeField (fun _ => β) x (C.frameTransport x y a)
  rw [hW,C.frameTransport_apply x y (C.frmT (TForm.wedge (fun _ => β) ω)),C.unfrm_frmT]
  rw [C.frameTransport_apply x y (fun _ => a), C.wedgeField_apply]
  unfold wedgeRaw
  rw [C.unfrm_frmT]
  apply PiLp.ext
  intro ⟨k,hk⟩
  cases k <;> rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem framedWedge_conjugate (i : Fin n) (x : V) :
    F x * W i * T x = C.wedgeField (fun _ => innerSL ℝ (b i)) x := by
  rw [C.wedgeField_frameTransport, mul_assoc]
  have he : F x * T x = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    change C.frameTransport x 0 (C.frameTransport 0 x u) = u
    rw [← comp_apply,C.frameTransport_comp,C.frameTransport_self]
  rw [he,mul_one]

theorem field_fderiv {E X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {A : X → E →L[ℂ] E} {u : X → E} {x : X}
    (hA : DifferentiableAt ℝ A x) (hu : DifferentiableAt ℝ u x) (v : X) :
    fderiv ℝ (fun y => A y (u y)) x v = A x (fderiv ℝ u x v) + (fderiv ℝ A x v) (u x) := by
  let R := (restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have hR := (R.hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  have h := fderiv_clm_apply (R.differentiableAt.comp x hA) hu
  rw [hR] at h
  exact congrArg (fun f : X →L[ℝ] E => f v) h

def codiffCoefficient (i : Fin n) (x : V) : H →L[ℂ] H :=
  C.volumeDensity x • (star (W i) * star (F x))

omit [MeasurableSpace V] [BorelSpace V] in
private theorem codiffField_conj (ω : TForm V) (i : Fin n) (x : V) :
    formConjReal (C.codiffField ω i x) = C.codiffCoefficient i x (formConjReal (C.frmT ω x)) := by
  unfold codiffField codiffCoefficient
  rw [formConjReal.map_smul]
  change C.volumeDensity x • Lam.cj V (Lam.bilTranspose (W i) (Lam.bilTranspose (F x) (C.frmT ω x))) = _
  have h (A : H →L[ℂ] H) (u : H) : Lam.cj V (Lam.bilTranspose A u) = star A (Lam.cj V u) := by
    simpa only [Lam.cj_cj] using conj_transpose_star A (Lam.cj V u)
  rw [h,h]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem codiffCoefficient_smooth (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.codiffCoefficient i) := by
  apply contDiff_complex_clm
  intro a
  let ω := C.unfrm (fun _ => formConjReal a)
  have hω : ω.Smooth := fun k => C.contDiff_unfrm contDiff_const k
  have h : (fun x => formConjReal (C.codiffField ω i x)) = (fun x => C.codiffCoefficient i x a) := by
    funext x
    rw [C.codiffField_conj ω i x]
    congr 1
    have h := congrFun (C.frmT_unfrm (fun _ => formConjReal a)) x
    dsimp only [ω] at *
    rw [h]
    exact Lam.cj_cj V a
  rw [← h]
  exact formConjReal.contDiff.comp (C.codiffField_smooth ω hω i)

set_option backward.isDefEq.respectTransparency false in
abbrev frameForward_smooth :=
  C.frameTransport_smooth.comp (contDiff_id.prodMk (contDiff_const (c := (0 : V))))

set_option backward.isDefEq.respectTransparency false in
abbrev frameBackward_smooth :=
  C.frameTransport_smooth.comp ((contDiff_const (c := (0 : V))).prodMk contDiff_id)

omit [MeasurableSpace V] [BorelSpace V] in
theorem framedTestCodiff (ω : testFormSubmodule (V := V)) (x : V) :
    C.frmT (C.hilbertTestCodifferential ω).val x =
      (C.volumeDensity x)⁻¹ • star (T x) (-∑ i : Fin n,
        fderiv ℝ (fun y => C.codiffCoefficient i y (C.frmT ω.val y)) x (b i)) := by
  let η := C.testFormConj ω
  rw [hilbertTestCodifferential,C.frmT_testFormConj]
  have he := congrFun (C.frmT_unfrm (C.codifferentialRaw η.val)) x
  change Lam.cj V (C.frmT (C.unfrm (C.codifferentialRaw η.val)) x) = _
  rw [he]
  change formConjReal (C.codifferentialRaw η.val x) = _
  unfold codifferentialRaw
  rw [formConjReal.map_smul]
  have h (A : H →L[ℂ] H) (u : H) : formConjReal (Lam.bilTranspose A u) = star A (formConjReal u) := by
    change Lam.cj V (Lam.bilTranspose A u) = star A (Lam.cj V u)
    simpa only [Lam.cj_cj] using conj_transpose_star A (Lam.cj V u)
  rw [h,formConjReal.map_neg,_root_.map_sum]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  have hη (y : V) : formConjReal (C.frmT η.val y) = C.frmT ω.val y := by
    change Lam.cj V (C.frmT (C.testFormConj ω).val y) = _
    rw [C.frmT_testFormConj,Lam.cj_cj]
  have hfun : (fun y => formConjReal (C.codiffField η.val i y)) =
      (fun y => C.codiffCoefficient i y (C.frmT ω.val y)) := by
    funext y
    rw [C.codiffField_conj,hη]
  have hf := ((C.codiffField_smooth η.val (fun k => (η.property k).1) i).differentiable (by simp)) x
  have hd := (formConjReal.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [show formConjReal ∘ C.codiffField η.val i = _ from hfun] at hd
  exact (congrArg (fun L : V →L[ℝ] H => L (b i)) hd).symm


omit [MeasurableSpace V] [BorelSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem frameBackward_fderiv {u : V → H} {x : V} (hu : DifferentiableAt ℝ u x) (v : V) :
    fderiv ℝ (fun y => T y (u y)) x v = T x (fderiv ℝ u x v) + (fderiv ℝ T x v) (u x) :=
  field_fderiv (C.frameBackward_smooth.differentiable (by simp) x) hu v

omit [MeasurableSpace V] [BorelSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem codiffCoefficient_fderiv (i : Fin n) {u : V → H} {x : V}
    (hu : DifferentiableAt ℝ u x) (v : V) :
    fderiv ℝ (fun y => C.codiffCoefficient i y (u y)) x v = C.codiffCoefficient i x (fderiv ℝ u x v) +
      (fderiv ℝ (C.codiffCoefficient i) x v) (u x) :=
  field_fderiv ((C.codiffCoefficient_smooth i).differentiable (by simp) x) hu v

end Bost.Lafforgue.Chart
