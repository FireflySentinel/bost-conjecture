module

public import Bost.Amenable.HigsonKasparovNuclearPartition
public import Bost.Amenable.HigsonKasparovNuclearPositive
public import Bost.Amenable.HigsonKasparovNuclearEncode
public import Bost.Amenable.HigsonKasparovNuclearMaps

@[expose] public noncomputable section

open Filter Topology TopologicalSpace Set OAI.WeakPureInfiniteness
open scoped CStarAlgebra ComplexOrder ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Lifting

local instance functionsRealModule {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : Type*} [Fintype n] :
    Module ℝ (CStarMatrix n n A) := Module.complexToReal _

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [CompleteSpace V]

omit [T2Space X] [LocallyCompactSpace X] [FiniteDimensional ℂ V] in
theorem exists_matrix_factorization {d : ℕ} (hd0 : 0 < d)
    (Φ : CStarMatrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ] (V →L[ℂ] V))
    [PartialOrder C₀(X, V →L[ℂ] V)] [StarOrderedRing C₀(X, V →L[ℂ] V)]
    (S : Finset C₀(X, V →L[ℂ] V)) {ε : ℝ} (hε : 0 < ε) {K : Set X} {n : ℕ} (hn0 : 0 < n)
    (y : Fin n → X) (φ : Fin n → C(X, ℝ)) (hφ0 : ∀ j x, 0 ≤ φ j x)
    (hφ1 : ∀ x, ∑ j, φ j x ≤ 1) (hφK : ∀ x ∈ K, ∑ j, φ j x = 1)
    (hφc : ∀ j, HasCompactSupport (φ j)) (hKS : ∀ x ∉ K, ∀ f ∈ S, ‖f x‖ < ε / 3)
    (hφU : ∀ j x, φ j x ≠ 0 → ∀ f ∈ S, ‖f x - f (y j)‖ < ε / 3) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ α : C₀(X, V →L[ℂ] V) →L[ℂ] CStarMatrix (Fin m) (Fin m) ℂ,
      ∃ β : CStarMatrix (Fin m) (Fin m) ℂ →L[ℂ] C₀(X, V →L[ℂ] V),
      CompletelyPositive α ∧ CompletelyPositive β ∧ ‖α‖ ≤ 1 ∧ ‖β‖ ≤ 1 ∧
        ∀ f ∈ S, ‖β (α f) - f‖ < ε := by
  let a₀ : Fin d := ⟨0, hd0⟩
  refine ⟨n * d, Nat.mul_pos hn0 hd0, encodeMap Φ y, decodeMap Φ φ hφ0 hφ1 hφc a₀,
    ?_, ?_, encodeMap_norm Φ y, decodeMap_norm Φ φ hφ0 hφ1 hφc a₀, fun f hf => ?_⟩
  · exact completelyPositive_of_starHom (evaluationBlock Φ y) (encodeMap Φ y) fun _ => rfl
  · let := CStarAlgebra.spectralOrder (X →ᵇ (V →L[ℂ] V))
    let := CStarAlgebra.spectralOrderedRing (X →ᵇ (V →L[ℂ] V))
    let ι : C₀(X, V →L[ℂ] V) →⋆ₙₐ[ℂ] (X →ᵇ (V →L[ℂ] V)) :=
      { toFun := fun f => f.toBCF
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        map_star' := fun _ => rfl }
    have hι : Function.Injective ι := fun f g h =>
      ZeroAtInftyContinuousMap.ext fun x => congrArg (fun F : X →ᵇ (V →L[ℂ] V) => F x) h
    exact completelyPositive_of_injective (decodeMap Φ φ hφ0 hφ1 hφc a₀)
      (compression (constantBlock (X →ᵇ (V →L[ℂ] V)) n (n * d))
        (synthesisVector Φ φ hφ0 hφ1 a₀)) ι hι (compression_completelyPositive _ _)
      fun _ => rfl
  refine lt_of_le_of_lt (b := 2 * ε / 3) ?_ (by linarith)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  change ‖decodeMap Φ φ hφ0 hφ1 hφc a₀ (encodeMap Φ y f) x - f x‖ ≤ 2 * ε / 3
  have hval : decodeMap Φ φ hφ0 hφ1 hφc a₀ (encodeMap Φ y f) x =
      ∑ j, ((φ j x : ℝ) : ℂ) • f (y j) := by
    rw [decodeMap_value]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg _ ?_
    exact (congrArg Φ (evaluationBlock_diagonal Φ y f j)).trans (Φ.apply_symm_apply (f (y j)))
  have hsplit : (∑ j, ((φ j x : ℝ) : ℂ) • f (y j)) - f x =
      (∑ j, ((φ j x : ℝ) : ℂ) • (f (y j) - f x)) -
        ((1 - ∑ j, φ j x : ℝ) : ℂ) • f x := by
    simp only [smul_sub, Finset.sum_sub_distrib, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_sum, sub_smul, one_smul, Finset.sum_smul]
    abel
  have h1 : ‖∑ j, ((φ j x : ℝ) : ℂ) • (f (y j) - f x)‖ ≤ ε / 3 := by
    refine (norm_sum_le _ _).trans ?_
    have h2 (j : Fin n) : ‖((φ j x : ℝ) : ℂ) • (f (y j) - f x)‖ ≤ φ j x * (ε / 3) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hφ0 j x)]
      rcases eq_or_ne (φ j x) 0 with h0 | h0
      · rw [h0, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hφ0 j x)
      rw [norm_sub_rev]
      exact (hφU j x h0 f hf).le
    refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (hφ1 x) (by positivity)).trans (one_mul _).le
  have h3 : ‖((1 - ∑ j, φ j x : ℝ) : ℂ) • f x‖ ≤ ε / 3 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hφ1 x))]
    by_cases hx : x ∈ K
    · rw [hφK x hx, sub_self, zero_mul]
      positivity
    have hf' : ‖f x‖ < ε / 3 := hKS x hx f hf
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hf'.le
    exact sub_le_self 1 (Finset.sum_nonneg fun j _ => hφ0 j x)
  rw [hval, hsplit]
  exact (norm_sub_le _ _).trans (by linarith)

theorem nuclear_zeroAtInfty [PartialOrder C₀(X, V →L[ℂ] V)] [StarOrderedRing C₀(X, V →L[ℂ] V)] :
    Nuclear C₀(X, V →L[ℂ] V) := by
  classical
  intro S ε hε
  obtain ⟨K, n, y, φ, hφ0, hφ1, hφK, hφc, hKS, hφU, hn⟩ := exists_subordinate_partition S hε
  have trivialCase (h : ∀ f ∈ S, ‖f‖ < ε) :
      ∃ m : ℕ, 1 ≤ m ∧ ∃ α : C₀(X, V →L[ℂ] V) →L[ℂ] CStarMatrix (Fin m) (Fin m) ℂ,
        ∃ β : CStarMatrix (Fin m) (Fin m) ℂ →L[ℂ] C₀(X, V →L[ℂ] V),
        CompletelyPositive α ∧ CompletelyPositive β ∧ ‖α‖ ≤ 1 ∧ ‖β‖ ≤ 1 ∧
          ∀ f ∈ S, ‖β (α f) - f‖ < ε := by
    refine ⟨1, le_rfl, 0, 0, fun m x _ => ?_, fun m x _ => ?_,
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_,
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun N => ?_, fun f hf => ?_⟩
    · exact le_of_eq (CStarMatrix.ext fun i j => rfl)
    · exact le_of_eq (CStarMatrix.ext fun i j => rfl)
    · rw [zero_apply, norm_zero, one_mul]
      exact norm_nonneg f
    · rw [zero_apply, norm_zero, one_mul]
      exact norm_nonneg N
    · rw [zero_apply, zero_sub, norm_neg]
      exact h f hf
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ V) with hd0 | hd0
  · have : Subsingleton V := Module.finrank_zero_iff.mp hd0
    refine trivialCase fun f _ => ?_
    have hz : f = 0 := ZeroAtInftyContinuousMap.ext fun x => Subsingleton.elim _ _
    rw [hz, norm_zero]
    exact hε
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · refine trivialCase fun f hf => ?_
    have h : ‖f‖ ≤ ε / 3 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
      exact (hKS x (by simp [hn hn0]) f hf).le
    linarith
  let bV := stdOrthonormalBasis ℂ V
  let Φ : CStarMatrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ ≃⋆ₐ[ℂ]
      (V →L[ℂ] V) :=
    ((CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (Module.finrank ℂ V)) (A := ℂ)).symm.trans
      Matrix.toEuclideanCLM).trans (bV.repr.symm.conjStarAlgEquiv)
  exact exists_matrix_factorization hd0 Φ S hε hn0 y φ hφ0 hφ1 hφK hφc hKS hφU

end Bost.Amenable.HigsonKasparov.Lifting
