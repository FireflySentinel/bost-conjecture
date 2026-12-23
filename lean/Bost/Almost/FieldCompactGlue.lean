module

public import Bost.Almost.FieldCovariance
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section
open Set Topology Filter ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue.FieldPair

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (P : FieldPair Z)

omit [CompactSpace Z] [T2Space Z] in
theorem rankOne_fiber_smul (z : Z) (a : ℂ) (x : (P.fiberPair z).Right) (y : (P.fiberPair z).Left) :
    (P.fiberPair z).rankOne (a • x) y = a • (P.fiberPair z).rankOne x y := by
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro w
    change P.pair z w (a • x) • y = a • (P.pair z w x • y)
    rw [map_smul,smul_eq_mul,mul_smul]
  · apply ContinuousLinearMap.ext
    intro w
    change P.pair z y w • (a • x) = a • (P.pair z y w • x)
    exact smul_comm _ _ _

def coreSectionR (c : P.R.Core) (f : C(Z,ℂ)) : P.R.sections := ⟨P.R.gen f c,P.R.gen_mem f c⟩

def coreSectionL (c : P.L.Core) (f : C(Z,ℂ)) : P.L.sections := ⟨P.L.gen f c,P.L.gen_mem f c⟩

variable (T : P.toBanachPair.Operator) (s : ∀ z, (P.fiberPair z).Operator) (hT : P.Evaluates T s)
  (hLocal : ∀ z ε, 0 < ε → ∃ (U : Set Z), IsOpen U ∧ z∈U ∧ ∃ (n : ℕ) (x : Fin n → P.R.Core) (y : Fin n → P.L.Core),
    ∀ w ∈ U, ‖s w-∑ i, (P.fiberPair w).rankOne (P.R.emb w (x i)) (P.L.emb w (y i))‖ ≤ ε)

include hT hLocal in
theorem evaluates_compact_of_local_coreApprox : T ∈ P.toBanachPair.compactOperators := by
  classical
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  choose U hU hz n x y happrox using fun z => hLocal z (ε/2) (half_pos hε)
  have hcov : (univ : Set Z) ⊆ ⋃ z, U z := fun z _ => mem_iUnion.mpr ⟨z,hz z⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  obtain ⟨φ,hφ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ (fun i : t => U i.val)
    (fun i => hU i.val) (locallyFinite_of_finite _) (by intro w hw; obtain ⟨z,hz',hw'⟩ := mem_iUnion₂.1 (ht hw); exact mem_iUnion.2 ⟨⟨z,hz'⟩,hw'⟩)
  let f (i : t) : C(Z,ℂ) := ⟨fun z => (φ i z : ℂ),Complex.continuous_ofReal.comp (φ i).continuous⟩
  let S_i (i : t) : P.toBanachPair.Operator := ∑ j : Fin (n i.val),
    P.toBanachPair.rankOne (P.coreSectionR (x i.val j) (f i)) (P.coreSectionL (y i.val j) 1)
  let S := ∑ i : t, S_i i
  have hS : S ∈ Submodule.span ℂ (Set.range fun p : P.R.sections × P.L.sections => P.toBanachPair.rankOne p.1 p.2) :=
    Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨(_, _), rfl⟩
  let R_i (i : t) (w : Z) : (P.fiberPair w).Operator := ∑ j : Fin (n i.val),
    (P.fiberPair w).rankOne (P.R.emb w (x i.val j)) (P.L.emb w (y i.val j))
  have hSi (i : t) : P.Evaluates (S_i i) (fun w => f i w • R_i i w) := by
    have h := Evaluates.sum Finset.univ (fun j _ => Evaluates.rankOne (P.coreSectionR (x i.val j) (f i)) (P.coreSectionL (y i.val j) 1))
    have he (w : Z) : (∑ j : Fin (n i.val), (P.fiberPair w).rankOne ((P.coreSectionR (x i.val j) (f i)).val w)
        ((P.coreSectionL (y i.val j) 1).val w))=f i w • R_i i w := by
      change (∑ j, (P.fiberPair w).rankOne (f i w • P.R.emb w (x i.val j)) ((1:ℂ) • P.L.emb w (y i.val j))) = _
      simp only [one_smul,Finset.smul_sum,R_i]
      apply Finset.sum_congr rfl
      intro j hj
      exact P.rankOne_fiber_smul w (f i w) (P.R.emb w (x i.val j)) (P.L.emb w (y i.val j))
    rw [show (fun w => f i w • R_i i w) = _ from (funext he).symm]
    exact h
  have hSE : P.Evaluates S (fun w => ∑ i : t, f i w • R_i i w) := Evaluates.sum Finset.univ (fun i _ => hSi i)
  refine ⟨S,hS,?_⟩
  rw [dist_eq_norm]
  refine ((hT.sub hSE).norm_le (half_pos hε).le fun w => ?_).trans_lt (half_lt_self hε)
  have h1 : ∑ i : t, f i w=1 := by
    change ∑ i : t, (φ i w : ℂ) = 1
    rw [← Complex.ofReal_sum,← finsum_eq_sum_of_fintype,φ.sum_eq_one (mem_univ w),Complex.ofReal_one]
  have he : s w-(∑ i : t, f i w • R_i i w)=∑ i : t, f i w • (s w-R_i i w) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h1,one_smul]
  rw [he]
  calc
    _ ≤ ∑ i : t, ‖f i w • (s w-R_i i w)‖ := norm_sum_le _ _
    _ ≤ ∑ i : t, φ i w*(ε/2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      change ‖(φ i w : ℂ)‖*‖s w-R_i i w‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg i w)]
      by_cases hw : φ i w=0
      · simp [hw]
      · have hw' : w ∈ U i.val := hφ i (subset_tsupport (φ i) (Function.mem_support.2 hw))
        exact mul_le_mul_of_nonneg_left (happrox i.val w hw') (φ.nonneg i w)
    _ = ε/2 := by rw [← Finset.sum_mul,← finsum_eq_sum_of_fintype,φ.sum_eq_one (mem_univ w),one_mul]

end Bost.Lafforgue.FieldPair
