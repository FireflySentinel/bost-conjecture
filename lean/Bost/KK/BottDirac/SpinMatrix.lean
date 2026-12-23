module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
open scoped InnerProductSpace

namespace Bost.KK.BottDirac

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

abbrev Amp (ι V : Type*) := PiLp 2 (fun _ : ι => V)

def opMatrix (T : ι → ι → (V →L[𝕜] V)) : Amp ι V →L[𝕜] Amp ι V :=
  ((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι => V)).symm : (ι → V) →L[𝕜] Amp ι V).comp
    ((ContinuousLinearMap.pi fun i => ∑ j, (T i j).comp (ContinuousLinearMap.proj j)).comp
      (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι => V) : Amp ι V →L[𝕜] (ι → V)))

theorem opMatrix_apply (T : ι → ι → (V →L[𝕜] V)) (ξ : Amp ι V) (i : ι) :
    opMatrix T ξ i = ∑ j, T i j (ξ j) := by simp [opMatrix]

theorem opMatrix_mul (T S : ι → ι → (V →L[𝕜] V)) :
    opMatrix (fun i j => ∑ k, T i k * S k j) = opMatrix T * opMatrix S := by
  refine ContinuousLinearMap.ext fun ξ => PiLp.ext fun i => ?_
  change opMatrix (fun i j => ∑ k, T i k * S k j) ξ i = opMatrix T (opMatrix S ξ) i
  simp only [opMatrix_apply, sum_apply, map_sum]
  change ∑ j, ∑ k, T i k (S k j (ξ j)) = ∑ k, ∑ j, T i k (S k j (ξ j))
  exact Finset.sum_comm

variable [CompleteSpace V]

theorem opMatrix_star (T : ι → ι → (V →L[𝕜] V)) :
    star (opMatrix T) = opMatrix (fun i j => star (T j i)) := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, opMatrix_apply, sum_inner, inner_sum,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

end Bost.KK.BottDirac
