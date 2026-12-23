module

public import Bost.Amenable.HigsonKasparovNuclearBlock

@[expose] public noncomputable section

open Filter Topology TopologicalSpace Set OAI.WeakPureInfiniteness
open scoped CStarAlgebra ComplexOrder ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Lifting

local instance synthesisRealModule {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : Type*} [Fintype n] :
    Module ℝ (CStarMatrix n n A) := Module.complexToReal _

section Units

variable {M : Type*} [CStarAlgebra M] {d : ℕ} (Φ : CStarMatrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ] M)

def matrixUnit (a b : Fin d) : M := Φ (CStarMatrix.ofMatrix (Matrix.single a b 1))

theorem matrixUnit_star_mul (a b c : Fin d) :
    star (matrixUnit Φ c a) * matrixUnit Φ c b = matrixUnit Φ a b := by
  simp only [matrixUnit]
  rw [← map_star, ← map_mul]
  congr 1
  change CStarMatrix.ofMatrix (Matrix.conjTranspose (Matrix.single c a (1 : ℂ)) *
    Matrix.single c b 1) = _
  rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]

theorem sum_smul_matrixUnit (N : CStarMatrix (Fin d) (Fin d) ℂ) :
    ∑ a, ∑ b, N a b • matrixUnit Φ a b = Φ N := by
    have h : N = ∑ a, ∑ b, N a b • (CStarMatrix.ofMatrix (Matrix.single a b (1 : ℂ)) :
        CStarMatrix (Fin d) (Fin d) ℂ) := by
      refine (Matrix.matrix_eq_sum_single (CStarMatrix.ofMatrix.symm N)).trans ?_
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      change Matrix.single a b (N a b) = N a b • Matrix.single a b (1 : ℂ)
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    conv_rhs => rw [h]
    simp only [_root_.map_sum, map_smul, matrixUnit]

theorem sum_matrixUnit_diagonal : ∑ a, matrixUnit Φ a a = 1 := by
  have h4 := sum_smul_matrixUnit Φ 1
  rw [map_one] at h4
  rw [← h4]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [CStarMatrix.one_apply_eq, one_smul]
  · intro b _ hb
    rw [CStarMatrix.one_apply_ne (Ne.symm hb), zero_smul]
  · simp

end Units

section Vectors

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] {d n : ℕ} (Φ : CStarMatrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ] (V →L[ℂ] V))
  (φ : Fin n → C(X, ℝ)) (hφ0 : ∀ j x, 0 ≤ φ j x) (hφ1 : ∀ x, ∑ j, φ j x ≤ 1)

def rootFunction (j : Fin n) (w : V →L[ℂ] V) : X →ᵇ (V →L[ℂ] V) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ((√(φ j x) : ℝ) : ℂ) • w)
    ((Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (map_continuous (φ j)))).smul continuous_const)
    ‖w‖ fun x => by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine mul_le_of_le_one_left (norm_nonneg w) (Real.sqrt_le_one.mpr ?_)
        exact (Finset.single_le_sum (fun i _ => hφ0 i x) (Finset.mem_univ j)).trans (hφ1 x)

def synthesisVector (a₀ : Fin d) (p : Fin n × Fin (n * d)) : X →ᵇ (V →L[ℂ] V) :=
  if (finProdFinEquiv.symm p.2).1 = p.1 then
    rootFunction φ hφ0 hφ1 p.1 (matrixUnit Φ a₀ (finProdFinEquiv.symm p.2).2) else 0

theorem synthesisVector_value (a₀ : Fin d) (j i : Fin n) (a : Fin d) (x : X) :
    synthesisVector Φ φ hφ0 hφ1 a₀ (j, finProdFinEquiv (i, a)) x =
      if i = j then ((√(φ j x) : ℝ) : ℂ) • matrixUnit Φ a₀ a else 0 := by
  simp only [synthesisVector, Equiv.symm_apply_apply]
  split_ifs <;> rfl

theorem synthesis_apply (a₀ : Fin d) (N : CStarMatrix (Fin (n * d)) (Fin (n * d)) ℂ) (x : X) :
    (∑ p, ∑ r, star (synthesisVector Φ φ hφ0 hφ1 a₀ p) *
        constantBlock (X →ᵇ (V →L[ℂ] V)) n (n * d) N p r * synthesisVector Φ φ hφ0 hφ1 a₀ r) x =
      ∑ j, ((φ j x : ℝ) : ℂ) • Φ (CStarMatrix.ofMatrix fun a b =>
        N (finProdFinEquiv (j, a)) (finProdFinEquiv (j, b))) := by
  let e : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
  let π := constantBlock (X →ᵇ (V →L[ℂ] V)) n (n * d)
  let v := synthesisVector Φ φ hφ0 hφ1 a₀
  change (∑ p, ∑ r, star (v p) * π N p r * v r) x = ∑ j, ((φ j x : ℝ) : ℂ) •
    Φ (CStarMatrix.ofMatrix fun a b => N (e (j, a)) (e (j, b)))
  have hev : (∑ p, ∑ r, star (v p) * π N p r * v r) x =
      ∑ p : Fin n × Fin (n * d), ∑ r : Fin n × Fin (n * d),
        star (v p x) * (π N p r) x * v r x := by
    simp only [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    rfl
  have hpi (j j' : Fin n) (p r : Fin (n * d)) : (π N (j, p) (j', r)) x =
      if j = j' then algebraMap ℂ (V →L[ℂ] V) (N p r) else 0 := by
    rw [show π N (j, p) (j', r) = _ from constantBlock_apply _ _ _ N j j' p r]
    split_ifs <;> rfl
  have hv (j i : Fin n) (a : Fin d) : v (j, e (i, a)) x =
      if i = j then ((√(φ j x) : ℝ) : ℂ) • matrixUnit Φ a₀ a else 0 :=
    synthesisVector_value Φ φ hφ0 hφ1 a₀ j i a x
  rw [hev, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hstep : (∑ p : Fin (n * d), ∑ r : Fin n × Fin (n * d), star (v (j, p) x) * (π N (j, p) r) x * v r x) =
      ∑ p : Fin (n * d), ∑ r : Fin (n * d),
        star (v (j, p) x) * algebraMap ℂ (V →L[ℂ] V) (N p r) * v (j, r) x := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [hpi, ite_eq_left rfl]
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hpi, ite_eq_right (Ne.symm hj'), mul_zero, zero_mul]
    · simp
  rw [hstep, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · rw [← sum_smul_matrixUnit Φ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single j, Finset.smul_sum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [hv, hv, ite_eq_left rfl, ite_eq_left rfl, star_smul, Complex.star_def,
        Complex.conj_ofReal, Algebra.algebraMap_eq_smul_one]
      simp only [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, matrixUnit_star_mul]
      congr 1
      rw [mul_left_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (hφ0 j x), mul_comm]
      rfl
    · intro i _ hi
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hv j i b, ite_eq_right hi, mul_zero]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun r _ => ?_
    rw [hv j i a, ite_eq_right hi, star_zero, zero_mul, zero_mul]
  · simp

theorem synthesis_frame_norm (a₀ : Fin d) :
    ‖∑ p, star (synthesisVector Φ φ hφ0 hφ1 a₀ p) * synthesisVector Φ φ hφ0 hφ1 a₀ p‖ ≤ 1 := by
  let e : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
  let v := synthesisVector Φ φ hφ0 hφ1 a₀
  change ‖∑ p, star (v p) * v p‖ ≤ 1
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x => ?_
  have h1 : (∑ p, star (v p) * v p) x = ((∑ j, φ j x : ℝ) : ℂ) • (1 : V →L[ℂ] V) := by
    have h2 : (∑ p, star (v p) * v p) x =
        ∑ p : Fin n × Fin (n * d), star (v p x) * v p x := by
      simp only [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      rfl
    have hv (j i : Fin n) (a : Fin d) : v (j, e (i, a)) x =
        if i = j then ((√(φ j x) : ℝ) : ℂ) • matrixUnit Φ a₀ a else 0 :=
      synthesisVector_value Φ φ hφ0 hφ1 a₀ j i a x
    rw [h2, Fintype.sum_prod_type, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · rw [← sum_matrixUnit_diagonal Φ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hv, ite_eq_left rfl, star_smul, Complex.star_def, Complex.conj_ofReal,
        smul_mul_smul_comm, matrixUnit_star_mul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hφ0 j x)]
    · intro i _ hi
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hv j i a, ite_eq_right hi, mul_zero]
    · simp
  rw [h1, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => hφ0 j x)]
  refine (mul_le_mul (hφ1 x) ContinuousLinearMap.norm_id_le (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

end Vectors

end Bost.Amenable.HigsonKasparov.Lifting
