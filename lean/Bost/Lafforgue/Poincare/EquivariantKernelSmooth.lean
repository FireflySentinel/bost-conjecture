module

public import Bost.Lafforgue.Poincare.EquivariantKernelIntegral
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

theorem contDiff_complex_clm {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    {L : Z → E →L[ℂ] F}
    (h : ∀ v, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => L z v)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L := by
  let b := Module.finBasis ℂ E
  let M := fun i => (ContinuousLinearMap.smulRightL ℂ E F ((b.coord i).toContinuousLinearMap)).restrictScalars ℝ
  have he : L = fun z => ∑ i, M i (L z (b i)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    change L z v = ∑ i, b.coord i v • L z (b i)
    simp only [← map_smul,← map_sum]
    exact congrArg (L z) (b.sum_repr v).symm
  rw [he]
  exact ContDiff.sum fun i _ => (M i).contDiff.comp (h (b i))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem frameTransport_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V × V => C.frameTransport z.1 z.2) := by
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  exact contDiff_complex_clm (fun v => C.frameTransport_apply_smooth v)

omit [MeasurableSpace V] [BorelSpace V] in
theorem volumeDensity_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) C.volumeDensity := by
  let b := Module.finBasis ℝ V
  have hM (i j : Fin (Module.finrank ℝ V)) :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => LinearMap.toMatrix b b ((C.frame x : V →L[ℝ] V) : V →ₗ[ℝ] V) i j) := by
    simp only [LinearMap.toMatrix_apply]
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => b.coord i ((C.frame x) (b j)))
    exact (b.coord i).toContinuousLinearMap.contDiff.comp (C.contDiff_frame.clm_apply contDiff_const)
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => LinearMap.det ((C.frame x : V →L[ℝ] V) : V →ₗ[ℝ] V)) := by
    simp only [← LinearMap.det_toMatrix b,Matrix.det_apply]
    apply ContDiff.sum
    intro σ _
    exact (contDiff_prod fun i _ => hM (σ i) i).const_smul σ.sign
  unfold volumeDensity
  exact hD.abs fun x => abs_pos.mp (show 0 < |LinearMap.det ((C.frame x : V →L[ℝ] V) : V →ₗ[ℝ] V)| from C.volumeDensity_pos x) 

end Chart

end Bost.Lafforgue
