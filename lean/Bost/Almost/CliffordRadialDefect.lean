module

public import Bost.Almost.CliffordRadialTransportBound
public import Bost.Almost.DiracCliffordDefectCovariance

@[expose] public noncomputable section

open Bost.Lafforgue.Dirac ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "H" => Lam V
local notation "n" => Module.finrank ℝ V
local notation "b" => stdOrthonormalBasis ℝ V
local instance radialDefectNormedAdd : NormedAddCommGroup H :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 fun k : Fin (n+1) => Fib V k))
local instance radialDefectComplex : NormedSpace ℂ H :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (n+1) => Fib V k))
local instance radialDefectReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance radialDefectOpNormedAdd : NormedAddCommGroup (H →L[ℂ] H) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance radialDefectOpComplex : NormedSpace ℂ (H →L[ℂ] H) :=
  ContinuousLinearMap.toNormedSpace
local instance radialDefectOpRing : NormedRing (H →L[ℂ] H) :=
  ContinuousLinearMap.toNormedRing
local instance radialDefectOpReal : NormedSpace ℝ (H →L[ℂ] H) := NormedSpace.restrictScalars ℝ ℂ _
local instance radialDefectInner : InnerProductSpace ℂ H := Dirac.instInnerProductSpaceLam
local instance radialDefectComplete : CompleteSpace H := Dirac.instCompleteSpaceLam

def cliffLinear : V →L[ℝ] (H →L[ℂ] H) :=
  ({ toFun := cliff
     map_add' := cliff_add
     map_smul' := cliff_smul } : V →ₗ[ℝ] (H →L[ℂ] H)).mkContinuous 1
       (fun v => (cliff_norm_le v).trans (by rw [one_mul]))

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffLinear_apply (v : V) : cliffLinear v=cliff v := rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialPrincipal_anticommute (x : V) (i : Fin n) (v : V) :
    C.localDiracPrincipal i x * cliff v = (-cliff v)*C.localDiracPrincipal i x := by
  have h := C.framedPrincipal_graded i x (cliffVector v)
  change C.localDiracPrincipal i x*cliff v=(cliffordGrade V (cliffVector v)).val*C.localDiracPrincipal i x at h
  rw [cliffVector_grade] at h
  exact h

def radialDiracField (x : V) : H →L[ℂ] H := cliff (cliffordRadialVector x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_radialDiracField : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialDiracField (V:=V)) :=
  (cliffLinear (V:=V)).contDiff.comp contDiff_cliffordRadialVector

def transportedRadialDiracField (g : Q) (x : V) : H →L[ℂ] H := cliff (C.transportedRadialVector g x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_transportedRadialDiracField (g : Q) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.transportedRadialDiracField g) :=
  (cliffLinear (V:=V)).contDiff.comp (C.contDiff_transportedRadialVector g)

omit [MeasurableSpace V] [BorelSpace V] in
theorem transportedRadialDiracField_norm_le (g : Q) (x : V) :
    ‖C.transportedRadialDiracField g x‖ ≤ 1 :=
  (cliff_norm_le _).trans (C.norm_transportedRadialVector_le g x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem transportedRadialDiracField_apply (g : Q) (x : V) (u : H) :
    C.transportedRadialDiracField g x (C.lamTransport g x u) =
      C.lamTransport g x (radialDiracField (g⁻¹ • x) u) := by
  have h := C.cliffordTransport_cliffVector g x (cliffordRadialVector (g⁻¹ • x))
  have he := congrArg Subtype.val h
  have h' : (C.lamTransport g x).conjStarAlgEquiv (radialDiracField (g⁻¹ • x)) =
      C.transportedRadialDiracField g x := by
    rw [transportedRadialDiracField,C.transportedRadialVector_pullback]
    exact he
  rw [← h',LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]

omit [MeasurableSpace V] [BorelSpace V] in
theorem exists_transportedRadialDiracField_fderiv_zero_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : Q, ∀ v : V,
      ‖fderiv ℝ (C.transportedRadialDiracField g) 0 v‖ ≤ B*‖v‖ := by
  obtain ⟨B,hB,hDer⟩ := C.exists_transportedRadialVector_fderiv_zero_bound
  refine ⟨B,hB,fun g v => ?_⟩
  have he := ((cliffLinear (V:=V)).hasFDerivAt.comp (0:V)
    ((C.contDiff_transportedRadialVector g).differentiable (by simp) 0).hasFDerivAt).fderiv
  have h := congrArg (fun T : V →L[ℝ] (H →L[ℂ] H) => T v) he
  change fderiv ℝ (C.transportedRadialDiracField g) 0 v =
      cliff (fderiv ℝ (C.transportedRadialVector g) 0 v) at h
  rw [h]
  exact (cliff_norm_le _).trans (hDer g v)

def radialDiracDefect (x : V) : H →L[ℂ] H :=
  C.localDiracDefect radialDiracField (-radialDiracField) x

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_radialDiracDefect : Continuous C.radialDiracDefect :=
  C.localDiracDefect_continuous _ _ contDiff_radialDiracField contDiff_radialDiracField.continuous.neg

private theorem firstOrderDefect_bound {X E I : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [Fintype I] (b₀ : I → X)
    (P : I → X → E →L[ℂ] E) (L A : X → E →L[ℂ] E) {B : ℝ}
    (hb : ∀ i, ‖b₀ i‖=1) (hA : ‖A 0‖ ≤ 1) (hDer : ∀ v, ‖fderiv ℝ A 0 v‖ ≤ B*‖v‖) :
    ‖firstOrderDefect b₀ P L A (-A) 0‖ ≤ (∑ i, ‖P i 0‖*B)+2*‖L 0‖ := by
  unfold firstOrderDefect
  have hsum : ‖∑ i, P i 0*fderiv ℝ A 0 (b₀ i)‖ ≤ ∑ i, ‖P i 0‖*B := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((hDer (b₀ i)).trans_eq (by rw [hb i,mul_one])) (norm_nonneg _))
  have hl : ‖L 0*A 0‖ ≤ ‖L 0‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hA)
  have hr : ‖(-A) 0*L 0‖ ≤ ‖L 0‖ := by
    refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [Pi.neg_apply,norm_neg]
    exact hA
  exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add hsum hl) hr).trans_eq (by ring)))

omit [MeasurableSpace V] [BorelSpace V] in
theorem norm_defect_at_zero (A : V → H →L[ℂ] H) {B : ℝ}
    (hA : ‖A 0‖ ≤ 1) (hDer : ∀ v, ‖fderiv ℝ A 0 v‖ ≤ B*‖v‖) :
    ‖C.localDiracDefect A (-A) 0‖ ≤
      (∑ i : Fin n, ‖C.localDiracPrincipal i 0‖*B)+2*‖C.localDiracLower 0‖ :=
  firstOrderDefect_bound b C.localDiracPrincipal C.localDiracLower A ((stdOrthonormalBasis ℝ V).orthonormal.norm_eq_one) hA hDer

include hs in
theorem radialDiracDefect_globally_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖C.radialDiracDefect x‖ ≤ B := by
  obtain ⟨B,hB,hDer⟩ := C.exists_transportedRadialDiracField_fderiv_zero_bound
  let M := (∑ i : Fin n, ‖C.localDiracPrincipal i 0‖*B)+2*‖C.localDiracLower 0‖
  have hM : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) hB)
    (mul_nonneg (by norm_num) (norm_nonneg _))
  refine ⟨M,hM,fun x => ?_⟩
  let g := (C.sec x)⁻¹
  have h := C.localDiracDefect_covariant_norm hs radialDiracField (-radialDiracField)
    (C.transportedRadialDiracField g) (-C.transportedRadialDiracField g)
    contDiff_radialDiracField (C.contDiff_transportedRadialDiracField g)
    (fun y i => C.radialPrincipal_anticommute y i (cliffordRadialVector y))
    (fun y i => C.radialPrincipal_anticommute y i (C.transportedRadialVector g y))
    g (C.transportedRadialDiracField_apply g) (fun y u => by
      change -(C.transportedRadialDiracField g y (C.lamTransport g y u)) =
        C.lamTransport g y (-(radialDiracField (g⁻¹ • y) u))
      exact (congrArg Neg.neg (C.transportedRadialDiracField_apply g y u)).trans
        ((C.lamTransport g y).map_neg _).symm)
    0
  have he : g⁻¹ • (0:V)=x := by dsimp only [g]; rw [inv_inv,C.sec_smul_zero]
  rw [he] at h
  exact h.symm.trans_le (C.norm_defect_at_zero (C.transportedRadialDiracField g)
    (C.transportedRadialDiracField_norm_le g 0) (hDer g))

end Bost.Lafforgue.Chart
