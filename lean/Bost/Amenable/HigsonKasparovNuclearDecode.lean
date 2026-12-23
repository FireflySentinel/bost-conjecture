module

public import Bost.Amenable.HigsonKasparovNuclearSynthesis

@[expose] public noncomputable section

open Filter Topology TopologicalSpace Set OAI.WeakPureInfiniteness
open scoped CStarAlgebra ComplexOrder ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Lifting

local instance decodeRealModule {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : Type*} [Fintype n] :
    Module ℝ (CStarMatrix n n A) := Module.complexToReal _

variable {X : Type*} [TopologicalSpace X]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {d n : ℕ} (Φ : CStarMatrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ] (V →L[ℂ] V))
  (φ : Fin n → C(X, ℝ)) (hφ0 : ∀ j x, 0 ≤ φ j x) (hφ1 : ∀ x, ∑ j, φ j x ≤ 1)
  (a₀ : Fin d)

def decodeValueMap :
    CStarMatrix (Fin (n * d)) (Fin (n * d)) ℂ →L[ℂ] (X →ᵇ (V →L[ℂ] V)) :=
  let := CStarAlgebra.spectralOrder (X →ᵇ (V →L[ℂ] V))
  let := CStarAlgebra.spectralOrderedRing (X →ᵇ (V →L[ℂ] V))
  compression (constantBlock (X →ᵇ (V →L[ℂ] V)) n (n * d)) (synthesisVector Φ φ hφ0 hφ1 a₀)

theorem decodeValueMap_value (N : CStarMatrix (Fin (n * d)) (Fin (n * d)) ℂ) (x : X) :
    decodeValueMap Φ φ hφ0 hφ1 a₀ N x = ∑ j, ((φ j x : ℝ) : ℂ) • Φ (CStarMatrix.ofMatrix fun a b =>
      N (finProdFinEquiv (j, a)) (finProdFinEquiv (j, b))) :=
  synthesis_apply Φ φ hφ0 hφ1 a₀ N x

theorem decodeValueMap_bound (N : CStarMatrix (Fin (n * d)) (Fin (n * d)) ℂ) :
    ‖decodeValueMap Φ φ hφ0 hφ1 a₀ N‖ ≤ ‖N‖ := by
  let := CStarAlgebra.spectralOrder (X →ᵇ (V →L[ℂ] V))
  let := CStarAlgebra.spectralOrderedRing (X →ᵇ (V →L[ℂ] V))
  refine (compression_norm_le (constantBlock (X →ᵇ (V →L[ℂ] V)) n (n * d))
    (synthesisVector Φ φ hφ0 hφ1 a₀) N).trans ?_
  exact (mul_le_mul_of_nonneg_right (synthesis_frame_norm Φ φ hφ0 hφ1 a₀)
    (norm_nonneg N)).trans (one_mul _).le

theorem decodeValueMap_zero (hφc : ∀ j, HasCompactSupport (φ j))
    (N : CStarMatrix (Fin (n * d)) (Fin (n * d)) ℂ) :
    Tendsto (decodeValueMap Φ φ hφ0 hφ1 a₀ N) (cocompact X) (𝓝 0) := by
  have h : Tendsto (fun x => ∑ j, ((φ j x : ℝ) : ℂ) •
      Φ (CStarMatrix.ofMatrix fun a b =>
        N (finProdFinEquiv (j, a)) (finProdFinEquiv (j, b)))) (cocompact X)
      (𝓝 (∑ _j : Fin n, (0 : V →L[ℂ] V))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    have h1 : Tendsto (fun x => ((φ j x : ℝ) : ℂ)) (cocompact X) (𝓝 0) := by
      have h2 := (hφc j).is_zero_at_infty
      have h3 := (Complex.continuous_ofReal.tendsto 0).comp h2
      rw [Complex.ofReal_zero] at h3
      exact h3
    simpa using h1.smul_const (Φ (CStarMatrix.ofMatrix fun a b =>
      N (finProdFinEquiv (j, a)) (finProdFinEquiv (j, b))))
  rw [Finset.sum_const_zero] at h
  exact h.congr fun x => (decodeValueMap_value Φ φ hφ0 hφ1 a₀ N x).symm

end Bost.Amenable.HigsonKasparov.Lifting
