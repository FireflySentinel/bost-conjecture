module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Bost.Lafforgue.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem frob_norm_sq {m k : Type*} [Fintype m] [Fintype k] (A : Matrix m k ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  have h : ∀ i j, ‖A i j‖ ^ (2 : ℝ) = A i j ^ 2 := fun i j => by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [Matrix.frobenius_norm_def]
  simp_rw [h]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

@[instance_reducible]
noncomputable def frobInnerProductSpace {m k : Type*} [Fintype m] [Fintype k] :
    InnerProductSpace ℝ (Matrix m k ℝ) :=
  { (inferInstance : NormedSpace ℝ (Matrix m k ℝ)) with
    inner := fun A B => ∑ i, ∑ j, A i j * B i j
    norm_sq_eq_re_inner := fun A => by
      rw [RCLike.re_to_real, frob_norm_sq]
      simp only [sq]
    conj_inner_symm := fun A B => by
      simp only [conj_trivial]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    add_left := fun A B C => by
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    smul_left := fun A B r => by
      simp only [Matrix.smul_apply, smul_eq_mul, conj_trivial, Finset.mul_sum, mul_assoc] }

namespace Frob

attribute [scoped instance] frobInnerProductSpace

scoped instance instCFC₁ :
    @ContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint _ _ _ _ _
      inferInstance inferInstance inferInstance inferInstance :=
  Matrix.IsHermitian.instContinuousFunctionalCalculus

scoped instance instCFC₂ :
    @ContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint _ _ _ _ _
      (@NormedRing.toRing _ Matrix.frobeniusNormedRing) inferInstance
      (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
        (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
          Matrix.frobeniusNormedRing))))
      (@NormedAlgebra.toAlgebra ℝ _ _ _ Matrix.frobeniusNormedAlgebra) :=
  Matrix.IsHermitian.instContinuousFunctionalCalculus

end Frob

open Frob

theorem frob_inner_def {m k : Type*} [Fintype m] [Fintype k] (A B : Matrix m k ℝ) :
    inner ℝ A B = ∑ i, ∑ j, A i j * B i j := rfl

theorem frob_norm_sq_eq_trace {m k : Type*} [Fintype m] [Fintype k] (A : Matrix m k ℝ) :
    ‖A‖ ^ 2 = Matrix.trace (Aᵀ * A) := by
  rw [frob_norm_sq, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem frob_norm_mul_orth_left {O A : Matrix ι ι ℝ} (hO : Oᵀ * O = 1) :
    ‖O * A‖ = ‖A‖ := by
  have h : ‖O * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frob_norm_sq_eq_trace, frob_norm_sq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem frob_norm_mul_orth_right {O A : Matrix ι ι ℝ} (hO : O * Oᵀ = 1) :
    ‖A * O‖ = ‖A‖ := by
  rw [← Matrix.frobenius_norm_transpose, Matrix.transpose_mul,
    frob_norm_mul_orth_left (by rwa [Matrix.transpose_transpose]), Matrix.frobenius_norm_transpose]

theorem frob_norm_conj_orth {O A : Matrix ι ι ℝ} (hO : Oᵀ * O = 1) :
    ‖O * A * Oᵀ‖ = ‖A‖ := by
  rw [frob_norm_mul_orth_right (by rwa [Matrix.transpose_transpose]), frob_norm_mul_orth_left hO]

omit [Fintype ι] [DecidableEq ι] in
theorem isSelfAdjoint_iff_transpose {A : Matrix ι ι ℝ} :
    IsSelfAdjoint A ↔ Aᵀ = A := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

omit [Fintype ι] [DecidableEq ι] in
theorem isHermitian_of_transpose {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hA]

theorem exists_orthogonal_cfc {A : Matrix ι ι ℝ} (hA : Aᵀ = A) :
    ∃ (O : Matrix ι ι ℝ) (μ : ι → ℝ), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      ∀ f : ℝ → ℝ, cfc f A = O * Matrix.diagonal (fun i => f (μ i)) * Oᵀ := by
  have hH := isHermitian_of_transpose hA
  have hU := hH.eigenvectorUnitary.2
  refine ⟨(hH.eigenvectorUnitary : Matrix ι ι ℝ), hH.eigenvalues, ?_, ?_, fun f => ?_⟩
  · have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  · have := Matrix.mem_unitaryGroup_iff.mp hU
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  · have e := Matrix.IsHermitian.cfc_eq hH f
    refine e.trans ?_
    rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    congr 2

theorem eq_orthogonal_diag {A : Matrix ι ι ℝ} (hA : Aᵀ = A) :
    ∃ (O : Matrix ι ι ℝ) (μ : ι → ℝ), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      A = O * Matrix.diagonal μ * Oᵀ ∧
      ∀ f : ℝ → ℝ, cfc f A = O * Matrix.diagonal (fun i => f (μ i)) * Oᵀ := by
  obtain ⟨O, μ, h1, h2, hf⟩ := exists_orthogonal_cfc hA
  refine ⟨O, μ, h1, h2, ?_, hf⟩
  have := hf id
  rw [cfc_id ℝ A ((isSelfAdjoint_iff_transpose).mpr hA)] at this
  exact this

theorem cfc_transpose (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : (cfc f A)ᵀ = cfc f A :=
  isSelfAdjoint_iff_transpose.mp (cfc_predicate f A)

theorem exp_eq_cfc {A : Matrix ι ι ℝ} (hA : Aᵀ = A) :
    NormedSpace.exp A = cfc Real.exp A :=
  (CFC.real_exp_eq_normedSpace_exp (isSelfAdjoint_iff_transpose.mpr hA)).symm

theorem exp_transpose_eq {A : Matrix ι ι ℝ} (hA : Aᵀ = A) :
    (NormedSpace.exp A)ᵀ = NormedSpace.exp A := by
  rw [← Matrix.exp_transpose, hA]

noncomputable def logm (p : Matrix ι ι ℝ) : Matrix ι ι ℝ := cfc Real.log p

theorem logm_transpose (p : Matrix ι ι ℝ) : (logm p)ᵀ = logm p := cfc_transpose p _

theorem logm_exp {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : logm (NormedSpace.exp A) = A := by
  have hsa := isSelfAdjoint_iff_transpose.mpr hA
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  rw [logm, exp_eq_cfc hA, ← cfc_comp Real.log Real.exp A hsa ((hfin.image _).continuousOn _)
    (hfin.continuousOn _)]
  rw [show (Real.log ∘ Real.exp) = id from funext fun x => Real.log_exp x]
  exact cfc_id ℝ A hsa

def IsPosM (p : Matrix ι ι ℝ) : Prop := pᵀ = p ∧ ∀ x ∈ spectrum ℝ p, 0 < x

theorem isPosM_exp {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : IsPosM (NormedSpace.exp A) := by
  have hsa := isSelfAdjoint_iff_transpose.mpr hA
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  refine ⟨exp_transpose_eq hA, ?_⟩
  rw [exp_eq_cfc hA, cfc_map_spectrum Real.exp A hsa (hfin.continuousOn _)]
  rintro _ ⟨x, -, rfl⟩
  exact Real.exp_pos x

theorem exp_logm {p : Matrix ι ι ℝ} (hp : IsPosM p) : NormedSpace.exp (logm p) = p := by
  have hsa := isSelfAdjoint_iff_transpose.mpr hp.1
  have hfin : (spectrum ℝ p).Finite := Matrix.finite_real_spectrum
  rw [exp_eq_cfc (logm_transpose p), logm, ← cfc_comp Real.exp Real.log p hsa
    ((hfin.image _).continuousOn _) (hfin.continuousOn _)]
  conv_rhs => rw [← cfc_id ℝ p hsa]
  exact cfc_congr fun x hx => Real.exp_log (hp.2 x hx)

theorem logm_injOn {p q : Matrix ι ι ℝ} (hp : IsPosM p) (hq : IsPosM q)
    (h : logm p = logm q) : p = q := by
  rw [← exp_logm hp, ← exp_logm hq, h]

theorem isPosM_iff_exists {p : Matrix ι ι ℝ} :
    IsPosM p ↔ ∃ A, Aᵀ = A ∧ NormedSpace.exp A = p :=
  ⟨fun hp => ⟨logm p, logm_transpose p, exp_logm hp⟩, fun ⟨_, hA, e⟩ => e ▸ isPosM_exp hA⟩

end Bost.Lafforgue.Geometry
