module

public import Bost.LocallyCompact.WeightedBanachPair
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section

open Set

namespace Bost.Lafforgue

open Bost.Analytic

section

variable {D : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D] (E : BanachPair ℂ D)

theorem rankOne_smul_left (c : ℂ) (x : E.Right) (y : E.Left) :
    E.rankOne (c • x) y = c • E.rankOne x y := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z <;> simp [map_smul]

theorem rankOne_smul_right (c : ℂ) (x : E.Right) (y : E.Left) :
    E.rankOne x (c • y) = c • E.rankOne x y := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z <;> simp [map_smul]

end

theorem exists_rank_sum_lt {R L V : Type*} [NormedAddCommGroup R]
    [NormedSpace ℂ R] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (rank : R → L → V)
    (rank_smul : ∀ (c : ℂ) (r : R) (l : L), rank (c • r) l = c • rank r l)
    {T : V} (hT : T ∈ (Submodule.span ℂ (Set.range fun p : R × L => rank p.1 p.2)).topologicalClosure) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (x : Fin n → R) (y : Fin n → L), ‖T - ∑ i, rank (x i) (y i)‖ < δ := by
  have hspan : ∀ S ∈ Submodule.span ℂ (Set.range fun p : R × L => rank p.1 p.2),
      ∃ (n : ℕ) (x : Fin n → R) (y : Fin n → L), S = ∑ i, rank (x i) (y i) := by
    intro S hS
    induction hS using Submodule.span_induction with
    | mem S hS =>
      obtain ⟨⟨x, y⟩, rfl⟩ := hS
      exact ⟨1, fun _ => x, fun _ => y, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | add S S' _ _ hS hS' =>
      obtain ⟨n, x, y, rfl⟩ := hS
      obtain ⟨n', x', y', rfl⟩ := hS'
      exact ⟨n + n', Fin.append x x', Fin.append y y', by simp [Fin.sum_univ_add]⟩
    | smul c S _ hS =>
      obtain ⟨n, x, y, rfl⟩ := hS
      exact ⟨n, fun i => c • x i, y, by simp [rank_smul, Finset.smul_sum]⟩
  have hT' : T ∈ closure (Submodule.span ℂ (Set.range fun p : R × L => rank p.1 p.2) :
      Set V) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hT
  obtain ⟨S, hS, hTS⟩ := Metric.mem_closure_iff.mp hT' δ hδ
  obtain ⟨n, x, y, rfl⟩ := hspan S hS
  exact ⟨n, x, y, by rwa [dist_eq_norm] at hTS⟩


section

variable {D : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D] (E : BanachPair ℂ D)

theorem exists_rankOne_sum_lt {T : E.Operator} (hT : T ∈ E.compactOperators) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (x : Fin n → E.Right) (y : Fin n → E.Left), ‖T - ∑ i, E.rankOne (x i) (y i)‖ < δ := by
  exact exists_rank_sum_lt E.rankOne (rankOne_smul_left E) hT hδ

end

theorem exists_rank_family_approx {R L V : Type*} [NormedAddCommGroup R]
    [NormedSpace ℂ R] [NormedAddCommGroup L] [NormedSpace ℂ L]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (rank : R → L → V)
    (rank_smul_left : ∀ c : ℂ, ∀ r l, rank (c • r) l = c • rank r l)
    (rank_smul_right : ∀ c : ℂ, ∀ r l, rank r (c • l) = c • rank r l)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) {k : X → V} (hk : Continuous k)
    (hkK : ∀ w, ∀ δ : ℝ, 0 < δ →
      ∃ (n : ℕ) (x : Fin n → R) (y : Fin n → L), ‖k w - ∑ i, rank (x i) (y i)‖ < δ)
    (hkA : ∀ w ∈ A, k w = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (y : Fin n → X → R) (ξ : Fin n → X → L),
      (∀ i, Continuous (y i)) ∧ (∀ i, Continuous (ξ i)) ∧
      (∀ i, ∀ w ∈ A, y i w = 0) ∧ (∀ i, ∀ w ∈ A, ξ i w = 0) ∧
      ∀ w, ‖k w - ∑ i, rank (y i w) (ξ i w)‖ ≤ ε := by
  have key : ∀ v : X, ∃ (m : ℕ) (a : Fin m → R) (b : Fin m → L),
      ‖k v - ∑ l, rank (a l) (b l)‖ < ε ∧ (v ∈ A → m = 0) := by
    intro v
    by_cases hv : v ∈ A
    · exact ⟨0, Fin.elim0, Fin.elim0, by simp [hkA v hv, hε], fun _ => rfl⟩
    · obtain ⟨m, a, b, h⟩ := hkK v ε hε
      exact ⟨m, a, b, h, fun h' => absurd h' hv⟩
  choose m a b hab hm using key
  let S : X → V := fun v => ∑ l, rank (a v l) (b v l)
  let V : X → Set X := fun v => {w | ‖k w - S v‖ < ε} ∩ ({_w | m v = 0} ∪ Aᶜ)
  have hVo : ∀ v, IsOpen (V v) := fun v =>
    (isOpen_lt (hk.sub continuous_const).norm continuous_const).inter
      (isOpen_const.union hA.isOpen_compl)
  have hcov : (univ : Set X) ⊆ ⋃ v, V v := by
    intro w _
    refine mem_iUnion.2 ⟨w, hab w, ?_⟩
    by_cases hw : w ∈ A
    · exact Or.inl (hm w hw)
    · exact Or.inr hw
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo hcov
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i : t => V i.1)
    (fun i => hVo i.1) (by
      intro w hw
      obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 (ht hw)
      exact mem_iUnion.2 ⟨⟨v, hv⟩, hwv⟩)
  have hsub : ∀ (i : t) (w : X), φ i w ≠ 0 → w ∈ V i.1 := fun i w h =>
    hφ i (subset_tsupport (φ i) (Function.mem_support.2 h))
  let r : t → X → ℂ := fun i w => ((Real.sqrt (φ i w) : ℝ) : ℂ)
  have hr : ∀ i, Continuous (r i) := fun i =>
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (φ i).continuous)
  have hrr : ∀ i w, r i w * r i w = (φ i w : ℂ) := by
    intro i w
    simp only [r, ← Complex.ofReal_mul, Real.mul_self_sqrt (φ.nonneg i w)]
  have hzero : ∀ (i : t), ∀ w ∈ A, Fin (m i.1) → r i w = 0 := by
    intro i w hw l
    have h : φ i w = 0 := by
      by_contra h
      rcases (hsub i w h).2 with h0 | h1
      · have h0' : m i.1 = 0 := h0
        have := l.pos
        omega
      · exact h1 hw
    simp [r, h]
  let y : (Σ i : t, Fin (m i.1)) → X → R := fun p w => r p.1 w • a p.1.1 p.2
  let ξ : (Σ i : t, Fin (m i.1)) → X → L := fun p w => r p.1 w • b p.1.1 p.2
  have hsum : ∀ w, ∑ p : (Σ i : t, Fin (m i.1)), rank (y p w) (ξ p w) = ∑ i : t, (φ i w : ℂ) • S i.1 := by
    intro w
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [y, ξ, S, rank_smul_left, rank_smul_right, smul_smul, hrr, Finset.smul_sum]
  have hest : ∀ w, ‖k w - ∑ i : t, (φ i w : ℂ) • S i.1‖ ≤ ε := by
    intro w
    have h1 : ∑ i : t, φ i w = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact φ.sum_eq_one (mem_univ w)
    have h2 : k w - ∑ i : t, (φ i w : ℂ) • S i.1 = ∑ i : t, (φ i w : ℂ) • (k w - S i.1) := by
      have hk1 : k w = ∑ i : t, (φ i w : ℂ) • k w := by
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, h1, Complex.ofReal_one, one_smul]
      conv_lhs => rw [hk1]
      rw [← Finset.sum_sub_distrib]
      simp only [smul_sub]
    rw [h2]
    calc ‖∑ i : t, (φ i w : ℂ) • (k w - S i.1)‖ ≤ ∑ i : t, ‖(φ i w : ℂ) • (k w - S i.1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : t, φ i w * ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (φ.nonneg i w)]
        by_cases h : φ i w = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (hsub i w h).1.le (φ.nonneg i w)
      _ = ε := by rw [← Finset.sum_mul, h1, one_mul]
  let e := Fintype.equivFin (Σ i : t, Fin (m i.1))
  refine ⟨Fintype.card (Σ i : t, Fin (m i.1)), fun j => y (e.symm j), fun j => ξ (e.symm j), ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    show Continuous fun w => r (e.symm j).1 w • a (e.symm j).1.1 (e.symm j).2
    exact (hr _).smul continuous_const
  · intro j
    show Continuous fun w => r (e.symm j).1 w • b (e.symm j).1.1 (e.symm j).2
    exact (hr _).smul continuous_const
  · intro j w hw
    show r (e.symm j).1 w • a (e.symm j).1.1 (e.symm j).2 = 0
    rw [hzero (e.symm j).1 w hw (e.symm j).2, zero_smul]
  · intro j w hw
    show r (e.symm j).1 w • b (e.symm j).1.1 (e.symm j).2 = 0
    rw [hzero (e.symm j).1 w hw (e.symm j).2, zero_smul]
  · intro w
    have he : ∑ j, rank (y (e.symm j) w) (ξ (e.symm j) w) = ∑ p : (Σ i : t, Fin (m i.1)), rank (y p w) (ξ p w) :=
      e.symm.sum_comp (fun p => rank (y p w) (ξ p w))
    show ‖k w - ∑ j, rank (y (e.symm j) w) (ξ (e.symm j) w)‖ ≤ ε
    rw [he, hsum]
    exact hest w

theorem exists_rankOne_family_approx {D : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D]
    (E : Bost.Analytic.BanachPair ℂ D) {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) {k : X → E.Operator} (hk : Continuous k)
    (hkK : ∀ w, k w ∈ E.compactOperators) (hkA : ∀ w ∈ A, k w = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (y : Fin n → X → E.Right) (ξ : Fin n → X → E.Left),
      (∀ i, Continuous (y i)) ∧ (∀ i, Continuous (ξ i)) ∧
      (∀ i, ∀ w ∈ A, y i w = 0) ∧ (∀ i, ∀ w ∈ A, ξ i w = 0) ∧
      ∀ w, ‖k w - ∑ i, E.rankOne (y i w) (ξ i w)‖ ≤ ε := by
  exact exists_rank_family_approx E.rankOne (rankOne_smul_left E) (rankOne_smul_right E)
    hA hk (fun w _ hδ => exists_rankOne_sum_lt E (hkK w) hδ) hkA hε

end Bost.Lafforgue
