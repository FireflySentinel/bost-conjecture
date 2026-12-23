module

public import Bost.Amenable.HigsonKasparovVacuumSplit
public import Bost.Amenable.HigsonKasparovEigenField

@[expose] public noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ZeroAtInfty ENNReal

namespace Bost.Amenable.HigsonKasparov

theorem norm_le_of_hilbertBasis_eigen {V κ : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (b : HilbertBasis κ ℂ V) (T : V →L[ℂ] V) (c : κ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C) (hT : ∀ i, T (b i) = c i • b i) : ‖T‖ ≤ C := by
  have hr (i : κ) (y : V) : b.repr (T y) i = c i * b.repr y i := by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    have h : (innerSL ℂ (b i)).comp T = c i • innerSL ℂ (b i) := by
      have hd : Dense (Submodule.span ℂ (Set.range b) : Set V) := by
        rw [Submodule.dense_iff_topologicalClosure_eq_top]
        exact b.dense_span
      refine ContinuousLinearMap.ext_on hd ?_
      rintro _ ⟨j, rfl⟩
      change ⟪b i, T (b j)⟫_ℂ = c i * ⟪b i, b j⟫_ℂ
      rw [hT, inner_smul_right]
      by_cases hij : i = j
      · rw [hij]
      · rw [b.orthonormal.2 hij, mul_zero, mul_zero]
    exact congrArg (fun f : V →L[ℂ] ℂ => f y) h
  refine opNorm_le_bound _ hC fun y => ?_
  rw [← b.repr.norm_map (T y), ← b.repr.norm_map y]
  refine lp.norm_le_of_tsum_le (p := 2) (by norm_num) (mul_nonneg hC (norm_nonneg _)) ?_
  have h₁ := (lp.memℓp (b.repr y)).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  have h₂ := (lp.memℓp (b.repr (T y))).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  rw [Real.mul_rpow hC (norm_nonneg _), lp.norm_rpow_eq_tsum (by norm_num) (b.repr y),
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i => ?_) h₂ (h₁.mul_left _)
  rw [← Real.mul_rpow hC (norm_nonneg _)]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
  rw [hr, norm_mul]
  exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)

namespace FockSpace.Diagonalization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : Submodule ℝ H} {h : D →ₗ[ℝ] H} {ι : Type*} (E : Diagonalization D h ι)

theorem block_zero_le : E.block 0 ≤ Submodule.span ℂ {FockSpace.vacuum (H := H)} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, hp, rfl⟩
  have hb : p.bosons = 0 := by
    by_contra hb
    have hm : p.boson ⟨0, Nat.pos_of_ne_zero hb⟩ ∈ count p :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_sum.mpr
        ⟨⟨0, Nat.pos_of_ne_zero hb⟩, Finset.mem_univ _, Multiset.mem_singleton_self _⟩))
    rw [show count p = 0 from hp] at hm
    exact Multiset.notMem_zero _ hm
  have hf : p.fermions = 0 := by
    by_contra hf
    have hm : p.fermion ⟨0, Nat.pos_of_ne_zero hf⟩ ∈ count p :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_sum.mpr
        ⟨⟨0, Nat.pos_of_ne_zero hf⟩, Finset.mem_univ _, Multiset.mem_singleton_self _⟩))
    rw [show count p = 0 from hp] at hm
    exact Multiset.notMem_zero _ hm
  have hv : E.basisVector p = FockSpace.vacuum := by
    obtain ⟨k, l, u, v⟩ := p
    change k = 0 at hb
    change l = 0 at hf
    subst hb hf
    exact congrArg₂ monomial (funext fun i : Fin 0 => i.elim0) (funext fun i : Fin 0 => i.elim0)
  rw [hv]
  exact Submodule.mem_span_singleton_self _

theorem vacuum_mem_block_zero : FockSpace.vacuum (H := H) ∈ E.block 0 := by
  let p : Mode ι := ⟨0, 0, Fin.elim0, Fin.elim0⟩
  have h := E.basisVector_mem p
  have hc : count p = 0 := by
    change (∑ i : Fin 0, {p.boson i}) + (∑ j : Fin 0, {p.fermion j}) = (0 : Multiset ι)
    rw [Fin.sum_univ_zero, add_zero]
  have hv : E.basisVector p = FockSpace.vacuum :=
    congrArg₂ monomial (funext fun i : Fin 0 => i.elim0) (funext fun i : Fin 0 => i.elim0)
  rwa [hc, hv] at h

theorem energy_ge_of_weights {r : ℝ} (hr : 0 ≤ r) (hw : ∀ i, r ≤ |E.weight i|)
    {ν : Multiset ι} (hν : ν ≠ 0) : r ^ 2 ≤ E.energy ν := by
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hν
  have h₁ : r ^ 2 ≤ E.weight i ^ 2 := by
    rw [← sq_abs (E.weight i)]
    exact pow_le_pow_left₀ hr (hw i) 2
  have h₂ : E.weight i ^ 2 ≤ (ν.map fun i => E.weight i ^ 2).sum :=
    Multiset.single_le_sum
      (fun x hx => by
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
        exact sq_nonneg _) _ (Multiset.mem_map_of_mem _ hi)
  rw [energy]
  exact h₁.trans (h₂.trans (le_mul_of_one_le_left ((sq_nonneg _).trans h₂) one_le_two))

theorem norm_excitedHom_le [CompleteSpace H] (g : C₀(ℝ, ℂ)) (x : ℝ) {r ε : ℝ} (hr : 0 ≤ r)
    (hε : 0 ≤ ε) (hw : ∀ i, r ≤ |E.weight i|) (hg : ∀ μ : ℝ, r ≤ |μ| → |x| ≤ |μ| → ‖g μ‖ ≤ ε) :
    ‖OddTransform.excitedHom E.oddTransform_isVacuum FockSpace.norm_vacuum g x‖ ≤ ε := by
  classical
  let c (j : E.EigenIndex) : ℂ := if j.1 = 0 then 0 else g (E.eigenValue x j)
  refine norm_le_of_hilbertBasis_eigen (E.eigenBasis x) _ c hε (fun j => ?_) (fun j => ?_)
  · change ‖if j.1 = 0 then 0 else g (E.eigenValue x j)‖ ≤ ε
    split_ifs with hj
    · rwa [norm_zero]
    have hs := E.eigenValue_sq x j
    have he := E.energy_ge_of_weights hr hw hj
    refine hg _ ?_ ?_
    · refine (abs_of_nonneg hr).symm.le.trans ?_
      refine (pow_le_pow_iff_left₀ (abs_nonneg r) (abs_nonneg _) two_ne_zero).mp ?_
      rw [sq_abs, sq_abs, hs]
      exact he.trans (le_add_of_nonneg_right (sq_nonneg x))
    · refine (pow_le_pow_iff_left₀ (abs_nonneg x) (abs_nonneg _) two_ne_zero).mp ?_
      rw [sq_abs, sq_abs, hs]
      exact le_add_of_nonneg_left (E.energy_nonneg _)
  · have hm : E.eigenBasis x j ∈ E.block j.1 := by
      rw [E.eigenBasis_apply]
      exact (E.eigenVector x j).property
    change E.oddTransform.fieldAt x g ((1 - rankOne ℂ FockSpace.vacuum FockSpace.vacuum)
      (E.eigenBasis x j)) = (if j.1 = 0 then 0 else g (E.eigenValue x j)) • E.eigenBasis x j
    rw [_root_.sub_apply, one_apply_eq_self, rankOne_apply]
    split_ifs with hj
    · rw [hj] at hm
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (E.block_zero_le hm)
      have hv : ⟪FockSpace.vacuum (H := H), FockSpace.vacuum⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, FockSpace.norm_vacuum, RCLike.ofReal_one, one_pow]
      rw [← ha, inner_smul_right, hv, mul_one, sub_self, map_zero, zero_smul]
    · have ho : ⟪FockSpace.vacuum (H := H), E.eigenBasis x j⟫_ℂ = 0 :=
        E.orthogonal_blocks (Ne.symm hj) ⟨_, E.vacuum_mem_block_zero⟩ ⟨_, hm⟩
      rw [ho, zero_smul, sub_zero]
      exact E.fieldHom_eigenBasis x g j

end FockSpace.Diagonalization

end Bost.Amenable.HigsonKasparov
