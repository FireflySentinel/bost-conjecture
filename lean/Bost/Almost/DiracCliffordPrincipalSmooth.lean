module

public import Bost.Almost.DiracCliffordDefect
public import Mathlib.Topology.Algebra.Module.Star

@[expose] public noncomputable section

open ContinuousLinearMap Bost.Lafforgue
open scoped InnerProductSpace

namespace Bost.Lafforgue.Chart

private theorem smooth_principal_aux {X R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R] [ContinuousStar R]
    (A B : X → R) (w : R) (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => A x*w*B x-star (A x*w*B x)) := by
  have h := (hA.mul (contDiff_const (c := w))).mul hB
  exact h.sub ((starL' ℝ : R ≃L[ℝ] R).contDiff.comp h)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

open Dirac
local notation "H" => Lam V
local notation "n" => Module.finrank ℝ V
local instance cliffordPrincipalSmoothComplex : NormedSpace ℂ H :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (n+1) => Fib V k))
local instance cliffordPrincipalSmoothReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance cliffordPrincipalSmoothOpReal : NormedSpace ℝ (H →L[ℂ] H) := NormedSpace.restrictScalars ℝ ℂ _
local instance cliffordPrincipalSmoothAlgebraReal : NormedAlgebra ℝ (H →L[ℂ] H) :=
  NormedAlgebra.restrictScalars ℝ ℂ _
local instance cliffordPrincipalSmoothStarReal : StarModule ℝ (H →L[ℂ] H) where
  star_smul r A := star_real_smul_clm r A
local instance cliffordPrincipalSmoothContinuousStar : ContinuousStar (H →L[ℂ] H) :=
  ⟨(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)).continuous⟩

set_option backward.isDefEq.respectTransparency false in
omit [MeasurableSpace V] [BorelSpace V] in
theorem localDiracPrincipal_smooth (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.localDiracPrincipal i) :=
  smooth_principal_aux _ _ _ C.frameForward_smooth C.frameBackward_smooth

end Bost.Lafforgue.Chart
