module

public import Bost.Almost.DiracCliffordTestCovariance
public import Bost.Almost.DiracCliffordMultiplierGraph
public import Bost.Almost.DiracCliffordDefect

@[expose] public noncomputable section

open Bost.Lafforgue.Dirac ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem norm_eq_of_intertwine_isometry (U : E ≃ₗᵢ[ℂ] E) (A B : E →L[ℂ] E)
    (h : ∀ u, A (U u)=U (B u)) : ‖A‖=‖B‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    obtain ⟨v,rfl⟩ := U.surjective u
    rw [h v,U.norm_map,U.norm_map]
    exact ContinuousLinearMap.le_opNorm _ _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    calc
      _ = ‖U (B u)‖ := (U.norm_map _).symm
      _ = ‖A (U u)‖ := congrArg norm (h u).symm
      _ ≤ ‖A‖*‖U u‖ := ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [U.norm_map]

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "H" => Lam V
local notation "Test" => testFormSubmodule (V:=V)
local notation "n" => Module.finrank ℝ V
local instance cliffordDefectCovarianceComplex : NormedSpace ℂ H :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (n+1) => Fib V k))
local instance cliffordDefectCovarianceReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance cliffordDefectCovarianceOpReal : NormedSpace ℝ (H →L[ℂ] H) := NormedSpace.restrictScalars ℝ ℂ _
local instance cliffordDefectCovarianceInner : InnerProductSpace ℂ H := Dirac.instInnerProductSpaceLam
local instance cliffordDefectCovarianceComplete : CompleteSpace H := Dirac.instCompleteSpaceLam

def cliffordTestAt (x : V) (u : H) : Test := by
  let φ : ContDiffBump x := ⟨1,2,one_pos,one_lt_two⟩
  exact ⟨C.unfrm (fun y => φ y • u),C.dense_isTest_unfrm (φ.contDiff.smul contDiff_const)
    (φ.hasCompactSupport.mono fun y hy hz => hy (by change φ y • u = 0; rw [hz,zero_smul]))⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem frmT_cliffordTestAt (x : V) (u : H) : C.frmT (C.cliffordTestAt x u).val x = u := by
  let φ : ContDiffBump x := ⟨1,2,one_pos,one_lt_two⟩
  change C.frmT (C.unfrm (fun y => φ y • u)) x=u
  rw [C.frmT_unfrm]
  have hφ : φ x=1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self one_pos.le)
  rw [hφ,one_smul]

include hs in
theorem localDiracDefect_covariant_apply (A B A' B' : V → H →L[ℂ] H)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hA' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A')
    (hPrincipal : ∀ x (i : Fin n), C.localDiracPrincipal i x * A x = B x*C.localDiracPrincipal i x)
    (hPrincipal' : ∀ x (i : Fin n), C.localDiracPrincipal i x * A' x = B' x*C.localDiracPrincipal i x)
    (g : Q)
    (hActA : ∀ x u, A' x (C.lamTransport g x u)=C.lamTransport g x (A (g⁻¹ • x) u))
    (hActB : ∀ x u, B' x (C.lamTransport g x u)=C.lamTransport g x (B (g⁻¹ • x) u))
    (x : V) (u : H) :
    C.localDiracDefect A' B' x (C.lamTransport g x u) =
      C.lamTransport g x (C.localDiracDefect A B (g⁻¹ • x) u) := by
  let y := g⁻¹ • x
  let ω := C.cliffordTestAt y u
  let ξ := C.testPointFieldMul A hA ω
  let ω' := C.cliffordActTestForm g ω
  let ξ' := C.cliffordActTestForm g ξ
  have hω : C.frmT ω.val y=u := C.frmT_cliffordTestAt y u
  have hω' : C.frmT ω'.val x=C.lamTransport g x u :=
    (C.frmT_actTestForm g ω x).trans (congrArg (C.lamTransport g x) hω)
  have hMul : C.frmT ξ.val = fun z => A z (C.frmT ω.val z) :=
    funext (C.frmT_testPointFieldMul A hA ω)
  have hMul' : C.frmT ξ'.val = fun z => A' z (C.frmT ω'.val z) := by
    funext z
    change C.frmT (C.cliffordActTestForm g ξ).val z =
      A' z (C.frmT (C.cliffordActTestForm g ω).val z)
    rw [C.frmT_actTestForm,C.frmT_actTestForm,hMul,hActA]
  have H₁ : C.framedTestDirac ξ' x-B' x (C.framedTestDirac ω' x) =
      C.localDiracDefect A' B' x (C.frmT ω'.val x) :=
    C.localDiracDefect_formula ω' ξ' A' B' x (hA'.differentiable (by simp) x) hMul' (hPrincipal' x)
  have H₂ : C.framedTestDirac ξ y-B y (C.framedTestDirac ω y) =
      C.localDiracDefect A B y (C.frmT ω.val y) :=
    C.localDiracDefect_formula ω ξ A B y (hA.differentiable (by simp) y) hMul (hPrincipal y)
  rw [hω'] at H₁
  rw [hω] at H₂
  calc
    _ = C.framedTestDirac ξ' x-B' x (C.framedTestDirac ω' x) := H₁.symm
    _ = C.lamTransport g x (C.framedTestDirac ξ y-B y (C.framedTestDirac ω y)) := by
      rw [(C.lamTransport g x).map_sub]
      change C.framedTestDirac (C.cliffordActTestForm g ξ) x -
        B' x (C.framedTestDirac (C.cliffordActTestForm g ω) x)=_
      rw [C.framedTestDirac_act hs,C.framedTestDirac_act hs,hActB]
    _ = _ := congrArg (C.lamTransport g x) H₂

include hs in
theorem localDiracDefect_covariant_norm (A B A' B' : V → H →L[ℂ] H)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hA' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A')
    (hPrincipal : ∀ x (i : Fin n), C.localDiracPrincipal i x * A x = B x*C.localDiracPrincipal i x)
    (hPrincipal' : ∀ x (i : Fin n), C.localDiracPrincipal i x * A' x = B' x*C.localDiracPrincipal i x)
    (g : Q)
    (hActA : ∀ x u, A' x (C.lamTransport g x u)=C.lamTransport g x (A (g⁻¹ • x) u))
    (hActB : ∀ x u, B' x (C.lamTransport g x u)=C.lamTransport g x (B (g⁻¹ • x) u))
    (x : V) :
    ‖C.localDiracDefect A' B' x‖=‖C.localDiracDefect A B (g⁻¹ • x)‖ := by
  exact @norm_eq_of_intertwine_isometry H (inferInstanceAs (NormedAddCommGroup H))
    (inferInstanceAs (NormedSpace ℂ H)) (C.lamTransport g x) (C.localDiracDefect A' B' x)
    (C.localDiracDefect A B (g⁻¹ • x))
    (C.localDiracDefect_covariant_apply hs A B A' B' hA hA' hPrincipal hPrincipal' g hActA hActB x)

end Bost.Lafforgue.Chart
