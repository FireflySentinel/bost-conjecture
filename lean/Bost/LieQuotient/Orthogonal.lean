module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open Set Filter Topology
open scoped Matrix

namespace Bost.LieQuotient

def orthogonalGL (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * g = 1}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.transpose_mul] at hg hh ⊢
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (g : Matrix (Fin n) (Fin n) ℝ)ᵀ, hg, Matrix.one_mul, hh]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have h1 : ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      have := Matrix.inv_eq_left_inv hg
      rw [← this, Matrix.coe_units_inv]
    rw [h1, Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hg

theorem mem_orthogonalGL {n : ℕ} (g : GL (Fin n) ℝ) :
    g ∈ orthogonalGL n ↔ (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * g = 1 := Iff.rfl

theorem isCompact_orthogonalMatrices (n : ℕ) :
    IsCompact {A : Matrix (Fin n) (Fin n) ℝ | Aᵀ * A = 1} := by
  have hclosed : IsClosed {A : Matrix (Fin n) (Fin n) ℝ | Aᵀ * A = 1} :=
    isClosed_eq (Continuous.matrix_mul
      (Continuous.matrix_transpose (continuous_id (X := Matrix (Fin n) (Fin n) ℝ)))
      (continuous_id (X := Matrix (Fin n) (Fin n) ℝ))) continuous_const
  have hbox : IsCompact (Set.pi univ fun _ : Fin n => Set.pi univ fun _ : Fin n => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hclosed ?_
  intro (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ * A = 1) i _ j _
  have hii : (Aᵀ * A) j j = 1 := by rw [hA, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hii
  have hle : A i j ^ 2 ≤ ∑ k, Aᵀ j k * A k j := by
    simp only [Matrix.transpose_apply]
    have : A i j ^ 2 = A i j * A i j := sq _
    rw [this]
    exact Finset.single_le_sum (f := fun k => A k j * A k j) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [hii] at hle
  exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hle)

theorem isCompact_orthogonalGL (n : ℕ) : IsCompact (orthogonalGL n : Set (GL (Fin n) ℝ)) := by
  let T : Set (Matrix (Fin n) (Fin n) ℝ × (Matrix (Fin n) (Fin n) ℝ)ᵐᵒᵖ) :=
    (fun A => (A, MulOpposite.op Aᵀ)) '' {A | Aᵀ * A = 1}
  have hT : IsCompact T := (isCompact_orthogonalMatrices n).image
    (continuous_id.prodMk (MulOpposite.continuous_op.comp continuous_id.matrix_transpose))
  have heq : (orthogonalGL n : Set (GL (Fin n) ℝ)) = Units.embedProduct _ ⁻¹' T := by
    ext g
    constructor
    · intro hg
      refine ⟨g, hg, ?_⟩
      have h1 : ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
          (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
        rw [Matrix.coe_units_inv, Matrix.inv_eq_left_inv hg]
      change _ = ((g : Matrix (Fin n) (Fin n) ℝ),
        MulOpposite.op ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
      rw [h1]
    · rintro ⟨A, hA, he⟩
      have hg : (g : Matrix (Fin n) (Fin n) ℝ) = A := by
        have := congrArg Prod.fst he
        simpa [Units.embedProduct] using this.symm
      change (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * g = 1
      rw [hg]
      exact hA
  rw [heq]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage hT

theorem trace_sq_le_mul_trace_mul_self {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q) :
    Q.trace ^ 2 ≤ n * (Q * Q).trace := by
  have h1 : (Q * Q).trace = ∑ i, ∑ j, Q i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : Q j i = Q i j := by
      have := congrFun (congrFun hQ i) j
      rwa [Matrix.transpose_apply] at this
    rw [this, sq]
  have h2 : ∑ i, Q i i ^ 2 ≤ ∑ i, ∑ j, Q i j ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => Q i j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n => Q i i)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  rw [h1]
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))

theorem trace_le_of_trace_pow_bounded {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    {C : ℝ} (hC : ∀ m : ℕ, (P ^ (2 ^ m)).trace ≤ C) : P.trace ≤ n := by
  by_contra hlt
  rw [not_le] at hlt
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [Matrix.trace] at hlt
    · exact_mod_cast h
  set r := P.trace / n with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ hn, one_mul]; exact hlt
  have key : ∀ m : ℕ, n * r ^ (2 ^ m) ≤ (P ^ (2 ^ m)).trace := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_one, pow_one, hr, mul_div_cancel₀ _ hn.ne']
    | succ m ih =>
      have hsym : (P ^ (2 ^ m))ᵀ = P ^ (2 ^ m) := by rw [Matrix.transpose_pow, hP]
      have hsq := trace_sq_le_mul_trace_mul_self _ hsym
      have hpos : 0 ≤ n * r ^ (2 ^ m) := by positivity
      have h2 : (n * r ^ (2 ^ m)) ^ 2 ≤ (P ^ (2 ^ m)).trace ^ 2 := pow_le_pow_left₀ hpos ih 2
      have e : P ^ (2 ^ m) * P ^ (2 ^ m) = P ^ (2 ^ (m + 1)) := by
        rw [← pow_add, pow_succ, mul_two]
      rw [e] at hsq
      have h3 : (n : ℝ) * (n * r ^ (2 ^ (m + 1))) = (n * r ^ (2 ^ m)) ^ 2 := by
        rw [pow_succ, pow_mul]; ring
      have h4 : (n : ℝ) * (n * r ^ (2 ^ (m + 1))) ≤ n * (P ^ (2 ^ (m + 1))).trace := by
        rw [h3]
        exact h2.trans hsq
      exact le_of_mul_le_mul_left h4 hn
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / n) hr1
  have hle : r ^ m ≤ r ^ (2 ^ m) := pow_le_pow_right₀ hr1.le (Nat.lt_two_pow_self).le
  have := (key m).trans (hC m)
  rw [div_lt_iff₀ hn] at hm
  nlinarith

theorem le_orthogonalGL_of_isCompact {n : ℕ} (G : Subgroup (GL (Fin n) ℝ))
    (hG : IsCompact (G : Set (GL (Fin n) ℝ)))
    (htr : ∀ g ∈ G, ∃ h ∈ G, (h : Matrix (Fin n) (Fin n) ℝ) = (g : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    G ≤ orthogonalGL n := by
  obtain ⟨C, hC⟩ := (hG.image (Continuous.matrix_trace Units.continuous_val :
    Continuous fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ).trace)).bddAbove
  have hbound : ∀ g ∈ G, ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ)).trace ≤ n := by
    intro g hg
    obtain ⟨h, hh, hhv⟩ := htr g hg
    have hP : ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ))ᵀ =
        (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    refine trace_le_of_trace_pow_bounded _ hP (C := C) fun m => hC ⟨(h * g) ^ (2 ^ m),
      G.pow_mem (G.mul_mem hh hg) _, ?_⟩
    change (((h * g) ^ (2 ^ m) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).trace = _
    rw [Units.val_pow_eq_pow_val, Units.val_mul, hhv]
  intro g hg
  let A : Matrix (Fin n) (Fin n) ℝ := g
  let A' : Matrix (Fin n) (Fin n) ℝ := (g⁻¹ : GL (Fin n) ℝ)
  have hAA' : A' * A = 1 := by
    change ((g⁻¹ * g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1
    rw [inv_mul_cancel, Units.val_one]
  let B : Matrix (Fin n) (Fin n) ℝ := A - A'ᵀ
  have hBB : (Bᵀ * B).trace = (Aᵀ * A).trace + (A'ᵀ * A').trace - 2 * n := by
    have e1 : Aᵀ * A'ᵀ = 1 := by rw [← Matrix.transpose_mul, hAA', Matrix.transpose_one]
    have e2 : Bᵀ * B = Aᵀ * A - Aᵀ * A'ᵀ - A' * A + A' * A'ᵀ := by
      simp only [B, Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [e2, e1, hAA', Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin, Matrix.trace_mul_comm A' A'ᵀ]
    ring
  have hnn : (Bᵀ * B).trace = ∑ i, ∑ j, B j i ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hle : (Bᵀ * B).trace ≤ 0 := by
    rw [hBB]
    have h1 := hbound g hg
    have h2 := hbound g⁻¹ (G.inv_mem hg)
    linarith
  have hzero : ∀ i j, B j i = 0 := by
    intro i j
    have hsum : ∑ i, ∑ j, B j i ^ 2 = 0 :=
      le_antisymm (hnn ▸ hle) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (B j i)).mp hsum i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (B j i)).mp hi j
      (Finset.mem_univ j)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp hij
  have hA : A = A'ᵀ := by
    ext j i
    have := hzero i j
    simp only [B, Matrix.sub_apply] at this
    linarith
  change Aᵀ * A = 1
  calc Aᵀ * A = (A'ᵀ)ᵀ * A := by rw [← hA]
    _ = 1 := by rw [Matrix.transpose_transpose, hAA']

end Bost.LieQuotient
