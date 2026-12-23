module

public import Bost.Lafforgue.Poincare.Fiber
public import Bost.Lafforgue.Poincare.Chart
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev TForm (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Type := (k : ℕ) → V → Alt V k

namespace TForm

noncomputable def d (ω : TForm V) : TForm V
  | 0 => 0
  | k + 1 => extDeriv (ω k)

def IsTest (ω : TForm V) : Prop :=
  ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω k) ∧ HasCompactSupport (ω k)

noncomputable def pullback (f : V → V) (ω : TForm V) : TForm V :=
  fun k A => (ω k (f A)).compContinuousLinearMap (fderiv ℝ f A)

noncomputable def wedge (α : V → V →L[ℝ] ℝ) (ω : TForm V) : TForm V
  | 0 => 0
  | k + 1 => fun A => wedge1 (α A) (ω k A)

noncomputable def smulFun (f : V → ℝ) (ω : TForm V) : TForm V :=
  fun k A => f A • ω k A

end TForm

variable [MeasurableSpace V] [BorelSpace V]
variable {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def vol : Measure V :=
  volume.withDensity fun A =>
    ENNReal.ofReal |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)|

noncomputable def frm {k : ℕ} (ω : V → Alt V k) (A : V) : Fib V k :=
  toFib V k ((ω A).compContinuousLinearMap ((C.frame A).symm : V →L[ℝ] V))

noncomputable def frmT (ω : TForm V) (A : V) : Lam V :=
  WithLp.toLp 2 fun k : Fin (Module.finrank ℝ V + 1) => C.frm (ω k) A

end Chart

noncomputable def TForm.act (g : Q) (ω : TForm V) : TForm V :=
  TForm.pullback (fun A => g⁻¹ • A) ω

end Bost.Lafforgue
