module

public import Bost.Analytic.CStarSqrtCommutator
public import Bost.Analytic.HilbertModuleCompactNondegenerate
public import Bost.Analytic.KasparovMonotoneApproximateUnit
public import Bost.Analytic.KasparovTechnicalCombination

@[expose] public section

noncomputable section
open Filter TopologicalSpace
open scoped Topology CStarAlgebra

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M : HilbertModule ℂ B)

local notation "D" => M.adjointable
local notation "J" => M.compactIdeal
local instance technicalSelectionOrder : PartialOrder D := CStarAlgebra.spectralOrder D
local instance technicalSelectionStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D


def technicalTolerance (n : ℕ) : ℝ := (1/2 : ℝ)^n

private theorem technicalTolerance_pos (n : ℕ) : 0 < technicalTolerance n := by unfold technicalTolerance; positivity

private theorem technicalTolerance_summable : Summable technicalTolerance :=
  summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)

private def firstOperators (a b c : ℕ → D) (n : ℕ) : Finset D := by
  classical
  exact ((Finset.range (n+1)).image a ∪ (Finset.range (n+1)).image b) ∪
    (Finset.range (n+1)).image c

omit [PartialOrder B] [StarOrderedRing B] in
private theorem mem_firstOperators_left (a b c : ℕ → D) {j n : ℕ} (hj : j ≤ n) :
    a j ∈ M.firstOperators a b c n := by
  classical
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
    (Finset.mem_image_of_mem a (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))))

omit [PartialOrder B] [StarOrderedRing B] in
private theorem mem_firstOperators_middle (a b c : ℕ → D) {j n : ℕ} (hj : j ≤ n) :
    b j ∈ M.firstOperators a b c n := by
  classical
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
    (Finset.mem_image_of_mem b (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))))

omit [PartialOrder B] [StarOrderedRing B] in
private theorem mem_firstOperators_right (a b c : ℕ → D) {j n : ℕ} (hj : j ≤ n) :
    c j ∈ M.firstOperators a b c n := by
  classical
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))

omit [PartialOrder B] [StarOrderedRing B] in
private theorem firstOperators_mono (a b c : ℕ → D) : Monotone (M.firstOperators a b c) := by
  classical
  intro i j hij
  have hIncl : Finset.range (i+1) ⊆ Finset.range (j+1) := by
    intro k hk
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.succ_le_succ hij))
  unfold firstOperators
  exact Finset.union_subset_union (Finset.union_subset_union (Finset.image_subset_image hIncl)
    (Finset.image_subset_image hIncl)) (Finset.image_subset_image hIncl)

omit [PartialOrder B] [StarOrderedRing B] in
private theorem norm_le_one_of_positiveContraction {x : D} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : ‖x‖ ≤ 1 :=
  (CStarAlgebra.norm_le_norm_of_le_of_nonneg h₁ h₀).trans
    (show ‖(1 : D)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)

omit [PartialOrder B] [StarOrderedRing B] in
private theorem norm_mul_le_norm_of_right_contraction (x y : D) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (mul_one _))

omit [PartialOrder B] [StarOrderedRing B] in
private theorem compactTechnicalSeries_summable (a b c E q : ℕ → D)
    (hE : ∀ n, 0 ≤ E n ∧ E n ≤ 1)
    (hEa : ∀ n j, j ≤ n → ‖(1-E n)*a j‖ ≤ technicalTolerance n)
    (hEc : ∀ n j, j ≤ n → ‖E n*c j-c j*E n‖ ≤ technicalTolerance n)
    (hq : ∀ n, ‖q n‖ ≤ 1)
    (hqComm : ∀ {n : ℕ}, 1 ≤ n → ∀ {d : D}, d ∈ M.firstOperators a b c n →
      ‖q n*d-d*q n‖ ≤ technicalTolerance n)
    (hRight : ∀ {n j : ℕ}, 1 ≤ n → j ≤ n → ‖E n*b j*q n‖ ≤ technicalTolerance n) :
    (∀ j, Summable (fun n => ‖q n*(1-E n)*q n*a j‖)) ∧
    (∀ j, Summable (fun n => ‖q n*E n*q n*b j‖)) ∧
    (∀ j, Summable (fun n => ‖q n*E n*q n*c j-c j*(q n*E n*q n)‖)) := by
  have hNormE (n : ℕ) : ‖E n‖ ≤ 1 := M.norm_le_one_of_positiveContraction (hE _).1 (hE _).2
  have hNormEc (n : ℕ) : ‖1-E n‖ ≤ 1 :=
    M.norm_le_one_of_positiveContraction (sub_nonneg.mpr (hE _).2) (sub_le_self _ (hE _).1)
  have hTwo : Summable fun n => technicalTolerance n+technicalTolerance n := technicalTolerance_summable.add technicalTolerance_summable
  have hThree : Summable fun n => technicalTolerance n+technicalTolerance n+technicalTolerance n := hTwo.add technicalTolerance_summable
  refine ⟨?_,?_,?_⟩
  all_goals intro j
  · apply hTwo.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop (max j 1)] with n hn
    have hj := (le_max_left j 1).trans hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (M.norm_conjugate_mul_le (q n) (1-E n) (a j) (hq n) (hNormEc n)).trans
      (add_le_add ((M.norm_mul_le_norm_of_right_contraction _ _ (hq n)).trans (hEa n j hj))
        (hqComm ((le_max_right j 1).trans hn) (M.mem_firstOperators_left a b c hj)))
  · apply hTwo.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop (max j 1)] with n hn
    have hj := (le_max_left j 1).trans hn
    have hpos := (le_max_right j 1).trans hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (M.norm_conjugate_mul_le (q n) (E n) (b j) (hq n) (hNormE n)).trans
      (add_le_add (hRight hpos hj) (hqComm hpos (M.mem_firstOperators_middle a b c hj)))
  · apply hThree.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop (max j 1)] with n hn
    have hj := (le_max_left j 1).trans hn
    have hq' := hqComm ((le_max_right j 1).trans hn) (M.mem_firstOperators_right a b c hj)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (M.norm_conjugate_commutator_le (q n) (E n) (c j) (hq n) (hNormE n)).trans
      (add_le_add (add_le_add hq' (hEc n j hj)) hq')

omit [PartialOrder B] [StarOrderedRing B] in
theorem exists_compactTechnicalSeries [SeparableSpace M.V] (a b c E : ℕ → D)
    (hE : ∀ n, 0 ≤ E n ∧ E n ≤ 1)
    (hEa : ∀ n j, j ≤ n → ‖(1-E n)*a j‖ ≤ technicalTolerance n)
    (hEb : ∀ n j, j ≤ n → E n*b j ∈ J)
    (hEc : ∀ n j, j ≤ n → ‖E n*c j-c j*E n‖ ≤ technicalTolerance n)
    (S : Set D) (hS : ∀ n, a n ∈ S ∧ b n ∈ S ∧ c n ∈ S)
    (P : (ℕ → D) → Prop)
    (hSelect : ∀ (F W : ℕ → Finset D) (δ : ℕ → ℝ), (∀ n, 0 < δ n) →
      (∀ n x, x ∈ W n → x.val ∈ M.compactOperators) →
      (∀ n x, x ∈ F n → x ∈ S) →
      ∃ u : ℕ → D, u 0=0 ∧ Monotone u ∧ P u ∧
        (∀ n, (u n).val ∈ M.compactOperators ∧ 0 ≤ u n ∧ u n ≤ 1) ∧
        (∀ n x, x ∈ W n → ‖x-u (n+1)*x‖ ≤ δ n) ∧
        (∀ n x, x ∈ F n → ‖x*u (n+1)-u (n+1)*x‖ < δ n)) :
    ∃ u : ℕ → D, u 0=0 ∧ Monotone u ∧ P u ∧ (∀ n, u n ∈ J) ∧ (∀ n, u n ≤ 1) ∧
      (∀ x, Tendsto (fun n => (u n).val x) atTop (𝓝 x)) ∧
      let q : ℕ → D := fun n => CFC.sqrt (u (n+1)-u n)
      (∀ j, Summable (fun n => ‖q n*(1-E n)*q n*a j‖)) ∧
      (∀ j, Summable (fun n => ‖q n*E n*q n*b j‖)) ∧
      (∀ j, Summable (fun n => ‖q n*E n*q n*c j-c j*(q n*E n*q n)‖)) := by
  classical
  let F := M.firstOperators a b c
  have hF (n : ℕ) : (F n).Nonempty := ⟨a 0,M.mem_firstOperators_left a b c (Nat.zero_le n)⟩
  have hFmono : Monotone F := M.firstOperators_mono a b c
  have hFS (n : ℕ) (x : D) (hx : x ∈ F n) : x ∈ S := by
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact (hS i).1
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact (hS i).2.1
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (hS i).2.2
  choose κ hκ hRoot using fun (n : ℕ) (d : D) =>
    exists_small_sqrt_commutator d (technicalTolerance_pos n)
  let θ (n : ℕ) : ℝ := (F n).inf' (hF n) (κ n)
  have hθ (n : ℕ) : 0 < θ n := (Finset.lt_inf'_iff (hF n)).mpr (fun d _ => hκ n d)
  have hθκ (n : ℕ) (d : D) (hd : d ∈ F n) : θ n ≤ κ n d := Finset.inf'_le _ hd
  let v := denseSeq M.V
  let R (j : ℕ) := M.adjointableRankOne (v j) (v j)
  let W (n : ℕ) : Finset D := ((Finset.range (n+2)).image R) ∪
    ((Finset.range (n+2)).image fun j => star (E (n+1)*b j))
  let L (n : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range (n+2), ‖b j‖
  have hL (n : ℕ) : 0 < L n := lt_add_of_pos_of_le zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hbL (n j : ℕ) (hj : j ≤ n+1) : ‖b j‖ ≤ L n :=
    (Finset.single_le_sum (fun i _ => norm_nonneg (b i)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
      (le_add_of_nonneg_left zero_le_one)
  let δ (n : ℕ) : ℝ := min (technicalTolerance (n+1))
    (min (technicalTolerance (n+1)^2 / L n) (min (θ n/4) (θ (n+1)/4)))
  have hδ (n : ℕ) : 0 < δ n := lt_min (technicalTolerance_pos _) (lt_min
    (div_pos (pow_pos (technicalTolerance_pos _) 2) (hL n))
    (lt_min (div_pos (hθ n) (by norm_num)) (div_pos (hθ (n+1)) (by norm_num))))
  have hδ₀ (n : ℕ) : δ n ≤ technicalTolerance (n+1) := min_le_left _ _
  have hδ₁ (n : ℕ) : δ n ≤ technicalTolerance (n+1)^2 / L n :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ (n : ℕ) : δ n ≤ θ n/4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₃ (n : ℕ) : δ n ≤ θ (n+1)/4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hW (n : ℕ) (d : D) (hd : d ∈ W n) : d.val ∈ M.compactOperators := by
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
      exact M.rankOne_mem_compact _ _
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
      have hj' : j ≤ n+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact (M.mem_compactIdeal _).mp (M.compactClosedStarIdeal.star_mem (hEb _ _ hj'))
  obtain ⟨u,hu₀,huMon,hP,hu,hApprox,hComm⟩ :=
    hSelect (fun n => F (n+1)) W δ hδ hW (fun n => hFS (n+1))
  have hu' (n : ℕ) : 0 ≤ u n ∧ u n ≤ 1 := (hu n).2
  have hNorm (n : ℕ) : ‖u n‖ ≤ 1 := M.norm_le_one_of_positiveContraction (hu' n).1 (hu' n).2
  have hDenseApprox (j : ℕ) : Tendsto (fun n => (u n).val (v j)) atTop (𝓝 (v j)) := by
    apply M.tendsto_compactApproximateUnit_apply u hu'
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (technicalTolerance_summable.tendsto_atTop_zero)
    filter_upwards [eventually_ge_atTop (max j 1)] with n hn
    have hn₁ : 1 ≤ n := (le_max_right j 1).trans hn
    have hj : j ≤ n := (le_max_left j 1).trans hn
    obtain ⟨i,rfl⟩ : ∃ i : ℕ, n = i+1 := ⟨n-1, by omega⟩
    rw [sub_mul, one_mul]
    refine (hApprox i (R j) ?_).trans (hδ₀ i)
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hStrong := M.tendsto_contraction_apply_of_denseRange v (denseRange_denseSeq _) u hNorm hDenseApprox
  let q (n : ℕ) := CFC.sqrt (u (n+1)-u n)
  have hq (n : ℕ) : ‖q n‖ ≤ 1 := by
    have h₀ : 0 ≤ u (n+1)-u n := sub_nonneg.mpr (huMon (Nat.le_succ n))
    have h₁ : u (n+1)-u n ≤ 1 := (sub_le_self _ (hu' n).1).trans (hu' (n+1)).2
    change ‖CFC.sqrt (u (n+1)-u n)‖ ≤ 1
    rw [CFC.norm_sqrt _ h₀]
    exact Real.sqrt_le_one.mpr (M.norm_le_one_of_positiveContraction h₀ h₁)
  have hqComm {n : ℕ} (hn : 1 ≤ n) {d : D} (hd : d ∈ F n) :
      ‖q n*d-d*q n‖ ≤ technicalTolerance n := by
    obtain ⟨i,rfl⟩ : ∃ i : ℕ, n = i+1 := ⟨n-1, by omega⟩
    have s₀ := hComm i d hd
    have s₁ := hComm (i+1) d (hFmono (Nat.le_succ (i+1)) hd)
    have h₀ : 0 ≤ u (i+1+1)-u (i+1) := sub_nonneg.mpr (huMon (Nat.le_succ (i+1)))
    have h₁ : u (i+1+1)-u (i+1) ≤ 1 := (sub_le_self _ (hu' (i+1)).1).trans (hu' (i+1+1)).2
    apply (hRoot (i+1) d _ h₀ h₁ ?_).le
    rw [show (u (i+1+1)-u (i+1))*d-d*(u (i+1+1)-u (i+1)) =
      (d*u (i+1)-u (i+1)*d)-(d*u (i+1+1)-u (i+1+1)*d) by noncomm_ring]
    exact ((norm_sub_le _ _).trans_lt (add_lt_add s₀ s₁)).trans_le
      ((add_le_add (hδ₃ i) (hδ₂ (i+1))).trans ((by linarith [hθ (i+1)] : θ (i+1)/4+θ (i+1)/4 ≤ θ (i+1)).trans
        (hθκ _ _ hd)))
  have hRight {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) : ‖E n*b j*q n‖ ≤ technicalTolerance n := by
    obtain ⟨i,rfl⟩ : ∃ i : ℕ, n = i+1 := ⟨n-1, by omega⟩
    have hMem : star (E (i+1)*b j) ∈ W i := Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    have hErr : ‖(1-u (i+1))*star (E (i+1)*b j)‖ ≤ δ i := by
      rw [sub_mul,one_mul]
      exact hApprox i _ hMem
    have hSq := M.norm_mul_sqrtIncrement_sq_le (E (i+1)*b j) (u (i+1)) (u (i+1+1))
      (huMon (Nat.le_succ (i+1))) (hu' (i+1+1)).2
    have hb' : ‖E (i+1)*b j‖ ≤ L i :=
      ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
        (M.norm_le_one_of_positiveContraction (hE _).1 (hE _).2) (norm_nonneg _)).trans_eq (one_mul _))).trans
        (hbL i j hj)
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (technicalTolerance_pos _).le
    refine hSq.trans ((mul_le_mul hb' (hErr.trans (hδ₁ i)) (norm_nonneg _) (hL i).le).trans_eq ?_)
    exact (mul_div_cancel₀ _ (ne_of_gt (hL i)))
  exact ⟨u,hu₀,huMon,hP,fun n => (M.mem_compactIdeal _).mpr (hu n).1,
    fun n => (hu' n).2,hStrong,M.compactTechnicalSeries_summable a b c E q hE hEa hEc hq hqComm hRight⟩

theorem exists_compactTechnicalSelection [SeparableSpace M.V] (a b c E : ℕ → D)
    (hE : ∀ n, 0 ≤ E n ∧ E n ≤ 1)
    (hEa : ∀ n j, j ≤ n → ‖(1-E n)*a j‖ ≤ technicalTolerance n)
    (hEb : ∀ n j, j ≤ n → E n*b j ∈ J)
    (hEc : ∀ n j, j ≤ n → ‖E n*c j-c j*E n‖ ≤ technicalTolerance n) :
    ∃ m k : D, 0 ≤ m ∧ 0 ≤ k ∧ m+k = 1 ∧
      (∀ j, k*a j ∈ J) ∧ (∀ j, m*b j ∈ J) ∧ (∀ j, m*c j-c j*m ∈ J) := by
  obtain ⟨u,hu₀,huMon,_,huJ,hu₁,hStrong,hA,hB,hC⟩ :=
    M.exists_compactTechnicalSeries a b c E hE hEa hEb hEc Set.univ (fun _ => ⟨trivial,trivial,trivial⟩)
      (fun _ => True) (by
      intro F W δ hδ hW _
      obtain ⟨u,hz,hMono,hu,hApprox,hComm⟩ := M.exists_monotoneQuasicentralCompactSequenceOn F W δ hδ hW
      exact ⟨u,hz,hMono,trivial,hu,hApprox,hComm⟩)
  obtain ⟨m,k,hm,hk,hs,hA',hB',hC'⟩ := M.exists_technicalCombination u E hu₀ huJ huMon hu₁ hE hStrong
  exact ⟨m,k,hm,hk,hs,fun j => hA' (a j) (hA j),fun j => hB' (b j) (hB j),fun j => hC' (c j) (hC j)⟩

theorem exists_compactTechnicalPartition [SeparableSpace M.V] {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (φ : R →⋆ₐ[ℂ] D) (I : OAI.Pureness.ClosedStarIdeal R) (a c : ℕ → R) (b : ℕ → D)
    (ha : ∀ j, a j ∈ I.ideal) (hb : ∀ v ∈ I.ideal, ∀ j, φ v*b j ∈ J) :
    ∃ m k : D, 0 ≤ m ∧ 0 ≤ k ∧ m+k = 1 ∧
      (∀ j, k*φ (a j) ∈ J) ∧ (∀ j, m*b j ∈ J) ∧ (∀ j, m*φ (c j)-φ (c j)*m ∈ J) := by
  classical
  let A (n : ℕ) := (Finset.range (n+1)).image a
  let C (n : ℕ) := (Finset.range (n+1)).image c
  have haMem (n : ℕ) (v : R) (hv : v ∈ A n) : v ∈ I.ideal := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact ha j
  choose e he he₀ he₁ heA heC using fun n =>
    OAI.Quasicentral.exists_quasicentral_contraction I (C n) (A n) (haMem n) (technicalTolerance_pos n)
  have hφ (v : R) (hv : 0 ≤ v) : 0 ≤ φ v := by
    obtain ⟨z,hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hv
    rw [hz,map_mul,map_star]
    exact star_mul_self_nonneg _
  have hφ₁ (n : ℕ) : φ (e n) ≤ 1 := sub_nonneg.mp (by
    simpa only [map_sub,map_one] using hφ (1-e n) (sub_nonneg.mpr (he₁ n)))
  have hSmall (v : R) : ‖φ v‖ ≤ ‖v‖ := NonUnitalStarAlgHom.norm_apply_le φ v
  refine M.exists_compactTechnicalSelection (φ ∘ a) b (φ ∘ c) (φ ∘ e)
    (fun n => ⟨hφ _ (he₀ n),hφ₁ n⟩) ?_ (fun n j _ => hb _ (he n) j) ?_
  · intro n j hj
    change ‖(1-φ (e n))*φ (a j)‖ ≤ _
    rw [sub_mul,one_mul,← map_mul,← map_sub]
    exact (hSmall _).trans (heA n _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
  · intro n j hj
    change ‖φ (e n)*φ (c j)-φ (c j)*φ (e n)‖ ≤ _
    rw [← norm_neg,neg_sub,← map_mul,← map_mul,← map_sub]
    exact (hSmall _).trans (heC n _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))).le

end Bost.Analytic.HilbertModule
