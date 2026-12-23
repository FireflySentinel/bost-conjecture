module

public import Bost.Amenable.HigsonKasparovNuclearDecode
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public noncomputable section

open Filter Topology TopologicalSpace Set OAI.WeakPureInfiniteness
open scoped CStarAlgebra ComplexOrder ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Lifting

local instance mapsRealModule {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : Type*} [Fintype n] :
    Module ℝ (CStarMatrix n n A) := Module.complexToReal _

variable {X : Type*} [TopologicalSpace X]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {d n : ℕ} (Φ : CStarMatrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ] (V →L[ℂ] V))
  (φ : Fin n → C(X, ℝ)) (hφ0 : ∀ j x, 0 ≤ φ j x) (hφ1 : ∀ x, ∑ j, φ j x ≤ 1)
  (hφc : ∀ j, HasCompactSupport (φ j)) (a₀ : Fin d)

def decodeFunction (N : CStarMatrix (Fin (n * d)) (Fin (n * d)) ℂ) : C₀(X, V →L[ℂ] V) :=
  ⟨⟨decodeValueMap Φ φ hφ0 hφ1 a₀ N, map_continuous (decodeValueMap Φ φ hφ0 hφ1 a₀ N)⟩,
    decodeValueMap_zero Φ φ hφ0 hφ1 a₀ hφc N⟩

theorem decodeFunction_bound (N : CStarMatrix (Fin (n * d)) (Fin (n * d)) ℂ) :
    ‖decodeFunction Φ φ hφ0 hφ1 hφc a₀ N‖ ≤ 1 * ‖N‖ := by
  rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  change ‖decodeValueMap Φ φ hφ0 hφ1 a₀ N‖ ≤ ‖N‖
  exact decodeValueMap_bound Φ φ hφ0 hφ1 a₀ N

def decodeLinear :
    CStarMatrix (Fin (n * d)) (Fin (n * d)) ℂ →ₗ[ℂ] C₀(X, V →L[ℂ] V) where
  toFun := decodeFunction Φ φ hφ0 hφ1 hφc a₀
  map_add' N M := ZeroAtInftyContinuousMap.ext fun x => by
    change decodeValueMap Φ φ hφ0 hφ1 a₀ (N + M) x =
      decodeValueMap Φ φ hφ0 hφ1 a₀ N x + decodeValueMap Φ φ hφ0 hφ1 a₀ M x
    exact congrArg (fun F : X →ᵇ (V →L[ℂ] V) => F x)
      ((decodeValueMap Φ φ hφ0 hφ1 a₀).map_add N M)
  map_smul' c N := ZeroAtInftyContinuousMap.ext fun x => by
    change decodeValueMap Φ φ hφ0 hφ1 a₀ (c • N) x = c • decodeValueMap Φ φ hφ0 hφ1 a₀ N x
    exact congrArg (fun F : X →ᵇ (V →L[ℂ] V) => F x)
      ((decodeValueMap Φ φ hφ0 hφ1 a₀).map_smul c N)

def decodeMap : CStarMatrix (Fin (n * d)) (Fin (n * d)) ℂ →L[ℂ] C₀(X, V →L[ℂ] V) :=
  (decodeLinear Φ φ hφ0 hφ1 hφc a₀).mkContinuous 1
    (decodeFunction_bound Φ φ hφ0 hφ1 hφc a₀)

theorem decodeMap_norm : ‖decodeMap Φ φ hφ0 hφ1 hφc a₀‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem decodeMap_value (N : CStarMatrix (Fin (n * d)) (Fin (n * d)) ℂ) (x : X) :
    decodeMap Φ φ hφ0 hφ1 hφc a₀ N x = ∑ j, ((φ j x : ℝ) : ℂ) • Φ (CStarMatrix.ofMatrix fun a b =>
      N (finProdFinEquiv (j, a)) (finProdFinEquiv (j, b))) :=
  decodeValueMap_value Φ φ hφ0 hφ1 a₀ N x

end Bost.Amenable.HigsonKasparov.Lifting
