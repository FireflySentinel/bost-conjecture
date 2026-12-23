module

public import Bost.KK.Bott11.Osc.Graph

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace Topology
open ContinuousLinearMap Filter

namespace Bost.KK.Bott11.Osc

theorem repr_diracBasis (i k : Index) :
    basis.repr (diracBasis i) k = ∑ j : Fin 2, unitWeight j i * basis.repr (basis (flipFun j i)) k := by
  rw [diracBasis, map_add, map_smul, map_smul, Fin.sum_univ_two]
  rfl

theorem unitWeight_flip (j : Fin 2) (i : Index) : unitWeight j (flipFun j i) = unitWeight j i :=
  ladderWeight_flip _ j i

theorem repr_basis_flip (j : Fin 2) (i k : Index) :
    basis.repr (basis (flipFun j i)) k = basis.repr (basis (flipFun j k)) i := by
  classical
  rw [basis.repr_apply_apply, basis.repr_apply_apply,
    orthonormal_iff_ite.mp basis.orthonormal k (flipFun j i),
    orthonormal_iff_ite.mp basis.orthonormal i (flipFun j k)]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h, flipFun_involutive j i]
  · rw [h, flipFun_involutive j k]

theorem inner_basis_diracBasis (i k : Index) :
    ⟪basis k, diracBasis i⟫_ℝ = ⟪diracBasis k, basis i⟫_ℝ := by
  rw [real_inner_comm (basis i), ← basis.repr_apply_apply, ← basis.repr_apply_apply,
    repr_diracBasis, repr_diracBasis]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k = flipFun j i
  · subst h
    rw [unitWeight_flip, repr_basis_flip j i]
  · have h' : i ≠ flipFun j k := fun e => h (by rw [e, flipFun_involutive j k])
    rw [basis.repr_self, basis.repr_self, lp.single_apply_ne _ _ _ h,
      lp.single_apply_ne _ _ _ h', mul_zero, mul_zero]

def ball (M : ℕ) : Finset Index := (finite_energy M).toFinset

theorem mem_ball (M : ℕ) (i : Index) : i ∈ ball M ↔ energy i ≤ M := Set.Finite.mem_toFinset _

theorem tendsto_ball : Tendsto ball atTop atTop := by
  refine Monotone.tendsto_atTop_finset (fun a b h i hi => ?_) fun i => ?_
  · rw [mem_ball] at hi ⊢
    exact hi.trans (Nat.cast_le.mpr h)
  · obtain ⟨M, hM⟩ := exists_nat_ge (energy i)
    exact ⟨M, (mem_ball M i).mpr hM⟩

theorem tendsto_truncation (x : HZ) :
    Tendsto (fun M => ∑ i ∈ ball M, basis.repr x i • basis i) atTop (𝓝 x) :=
  (basis.hasSum_repr x).comp tendsto_ball

theorem repr_sum_basis (S : Finset Index) (c : Index → ℝ) (k : Index) :
    basis.repr (∑ i ∈ S, c i • basis i) k = if k ∈ S then c k else 0 := by
  classical
  have h : basis.repr (∑ i ∈ S, c i • basis i) k = ∑ i ∈ S, if k = i then c i else 0 := by
    rw [basis.repr_apply_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, orthonormal_iff_ite.mp basis.orthonormal k i]
    split_ifs <;> simp
  rw [h, Finset.sum_ite_eq]

theorem mem_closure_of_weak (x y : HZ) (h : ∀ i, ⟪basis i, y⟫_ℝ = ⟪diracBasis i, x⟫_ℝ) :
    (x, y) ∈ closure (coreGraph : Set (HZ × HZ)) := by
  have hD (M : ℕ) : ∑ i ∈ ball M, basis.repr x i • diracBasis i =
      ∑ i ∈ ball M, basis.repr y i • basis i := by
    refine repr_ext basis fun k => ?_
    rw [repr_sum_basis]
    have hl : basis.repr (∑ i ∈ ball M, basis.repr x i • diracBasis i) k =
        ∑ i ∈ ball M, basis.repr x i * basis.repr (diracBasis i) k := by
      rw [basis.repr_apply_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right, basis.repr_apply_apply (diracBasis i)]
    have hy : basis.repr y k = ∑ j : Fin 2, unitWeight j k * basis.repr x (flipFun j k) := by
      rw [basis.repr_apply_apply, h, diracBasis, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, Fin.sum_univ_two, basis.repr_apply_apply x,
        basis.repr_apply_apply x]
    have hterm (j : Fin 2) : ∑ i ∈ ball M, basis.repr x i *
        (unitWeight j i * basis.repr (basis (flipFun j i)) k) =
        if k ∈ ball M then unitWeight j k * basis.repr x (flipFun j k) else 0 := by
      have e (i : Index) : basis.repr x i * (unitWeight j i * basis.repr (basis (flipFun j i)) k) =
          if i = flipFun j k then unitWeight j k * basis.repr x (flipFun j k) else 0 := by
        split_ifs with hi
        · subst hi
          rw [unitWeight_flip, flipFun_involutive j k, basis.repr_self, lp.single_apply_self]
          ring
        · have h' : k ≠ flipFun j i := fun e => hi (by rw [e, flipFun_involutive j i])
          rw [basis.repr_self, lp.single_apply_ne _ _ _ h', mul_zero, mul_zero]
      have hm : flipFun j k ∈ ball M ↔ k ∈ ball M := by rw [mem_ball, mem_ball, energy_flip]
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_ite_eq']
      exact if_congr hm rfl rfl
    rw [hl]
    simp only [repr_diracBasis, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hterm]
    rw [hy]
    split_ifs
    · rfl
    · exact Finset.sum_const_zero
  have hmem (M : ℕ) : (∑ i ∈ ball M, basis.repr x i • basis i,
      ∑ i ∈ ball M, basis.repr x i • diracBasis i) ∈ (coreGraph : Set (HZ × HZ)) := by
    have e : (∑ i ∈ ball M, basis.repr x i • basis i,
        ∑ i ∈ ball M, basis.repr x i • diracBasis i) =
        ∑ i ∈ ball M, basis.repr x i • (basis i, diracBasis i) :=
      Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)
    rw [e]
    exact coreGraph.sum_mem fun i _ => coreGraph.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have ht := (tendsto_truncation x).prodMk_nhds (tendsto_truncation y)
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun M => ?_)
  rw [← hD]
  exact hmem M

theorem graph_resolvent (a : ℝ) (ha : 0 < a) {z : HZ × HZ}
    (hz : z ∈ closure (coreGraph : Set (HZ × HZ))) :
    resolvent a ha z.2 = resolventD a ha z.1 ∧
      resolventD a ha z.2 = z.1 - (a ^ 2) • resolvent a ha z.1 := by
  have hc : IsClosed {z : HZ × HZ | resolvent a ha z.2 = resolventD a ha z.1 ∧
      resolventD a ha z.2 = z.1 - (a ^ 2) • resolvent a ha z.1} :=
    (isClosed_eq ((resolvent a ha).continuous.comp continuous_snd)
      ((resolventD a ha).continuous.comp continuous_fst)).inter
      (isClosed_eq ((resolventD a ha).continuous.comp continuous_snd)
        (continuous_fst.sub (((resolvent a ha).continuous.comp continuous_fst).const_smul (a ^ 2))))
  refine closure_minimal (fun z hz => ?_) hc hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    have h1 : resolvent a ha (diracBasis i) = (a ^ 2 + energy i)⁻¹ • diracBasis i := by
      rw [diracBasis, map_add, map_smul, map_smul, resolvent_basis, resolvent_basis, energy_flip,
        energy_flip, smul_add, smul_comm (unitWeight 0 i), smul_comm (unitWeight 1 i)]
    have h2 : resolventD a ha (diracBasis i) =
        (a ^ 2 + energy i)⁻¹ • (energy i • basis i) := by
      rw [← dirac_second, Fin.sum_univ_two, diracBasis, map_add, map_smul, map_smul,
        resolventD_basis, resolventD_basis, energy_flip, energy_flip, smul_add,
        smul_comm (unitWeight 0 i), smul_comm (unitWeight 1 i)]
    refine ⟨?_, ?_⟩
    · change resolvent a ha (diracBasis i) = resolventD a ha (basis i)
      rw [h1, resolventD_basis]
    · change resolventD a ha (diracBasis i) = basis i - (a ^ 2) • resolvent a ha (basis i)
      rw [h2, resolvent_basis, smul_smul, smul_smul]
      have e : (a ^ 2 + energy i)⁻¹ * energy i = 1 - a ^ 2 * (a ^ 2 + energy i)⁻¹ := by
        have := denom_ne a ha i
        field_simp
        ring
      rw [e, sub_smul, one_smul]
  | zero => simp
  | add z w _ _ hz hw =>
    obtain ⟨z1, z2⟩ := hz
    obtain ⟨w1, w2⟩ := hw
    refine ⟨?_, ?_⟩
    · change resolvent a ha (z.2 + w.2) = resolventD a ha (z.1 + w.1)
      rw [map_add, map_add, z1, w1]
    · change resolventD a ha (z.2 + w.2) = (z.1 + w.1) - (a ^ 2) • resolvent a ha (z.1 + w.1)
      rw [map_add, map_add, z2, w2, smul_add]
      abel
  | smul c z _ hz =>
    obtain ⟨z1, z2⟩ := hz
    refine ⟨?_, ?_⟩
    · change resolvent a ha (c • z.2) = resolventD a ha (c • z.1)
      rw [map_smul, map_smul, z1]
    · change resolventD a ha (c • z.2) = c • z.1 - (a ^ 2) • resolvent a ha (c • z.1)
      rw [map_smul, map_smul, z2, smul_sub, smul_comm]

end Bost.KK.Bott11.Osc
