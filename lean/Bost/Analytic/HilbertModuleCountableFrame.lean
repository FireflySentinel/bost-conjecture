module

public import Bost.Analytic.HilbertModuleFiniteFrames
public import Mathlib.Data.Nat.Pairing

@[expose] public section

noncomputable section
open Filter TopologicalSpace
open scoped Topology CStarAlgebra

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M : HilbertModule ℂ B)

local notation "D" => M.adjointable
local instance countableFrameOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance countableFrameStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _


private theorem exists_finiteFrame_array {ι : Type*} [Fintype ι] (x : ι → M.V) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ w : Fin n → M.V,
      let u : D := ∑ j, M.adjointableRankOne (w j) (w j)
      0 ≤ u ∧ u ≤ 1 ∧ ∀ j, ‖x j-u.val (x j)‖ < ε := by
  classical
  obtain ⟨n,z,h⟩ := M.exists_finiteFrame_approximation x hε
  let F := Fintype.equivFin (Fin n × ι)
  let w (p : Fin (Fintype.card (Fin n × ι))) := z (F.symm p)
  refine ⟨_,w,?_⟩
  have hSum : (∑ i, M.adjointableRankOne (w i) (w i)) = ∑ i, M.adjointableRankOne (z i) (z i) :=
    Fintype.sum_equiv F.symm _ _ (fun _ => rfl)
  simpa only [hSum] using h

private def frameBlockPairs (d : ℕ → ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n).biUnion fun i => (Finset.range (d i)).image fun j => (i,j)

@[simp] private theorem mem_frameBlockPairs (d : ℕ → ℕ) (n : ℕ) (p : ℕ × ℕ) :
    p ∈ frameBlockPairs d n ↔ p.1 < n ∧ p.2 < d p.1 := by
  rcases p with ⟨i,j⟩
  simp [frameBlockPairs]

private def frameUnpair : ℕ ↪ ℕ × ℕ := ⟨Nat.unpair, fun _ _ h =>
  (Nat.pair_unpair _).symm.trans ((congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) h).trans (Nat.pair_unpair _))⟩

private theorem mem_unpairPrefix (k : ℕ) (p : ℕ × ℕ) :
    p ∈ (Finset.range k).map frameUnpair ↔ Nat.pair p.1 p.2 < k := by
  refine Finset.mem_map.trans ⟨?_,?_⟩
  · rintro ⟨a,ha,rfl⟩
    change Nat.pair (Nat.unpair a).1 (Nat.unpair a).2 < k
    rw [Nat.pair_unpair]
    exact Finset.mem_range.mp ha
  · intro hp
    refine ⟨Nat.pair p.1 p.2,Finset.mem_range.mpr hp,?_⟩
    change Nat.unpair (Nat.pair p.1 p.2) = p
    exact Nat.unpair_pair p.1 p.2

omit [PartialOrder B] [StarOrderedRing B] in
private theorem sum_unpairPrefix (f : ℕ × ℕ → D) (k : ℕ) :
    (∑ i ∈ Finset.range k, f (Nat.unpair i)) = ∑ p ∈ (Finset.range k).map frameUnpair, f p :=
  (Finset.sum_map (Finset.range k) frameUnpair f).symm

omit [PartialOrder B] [StarOrderedRing B] in
private theorem sum_frameBlockPairs (f : ℕ × ℕ → D) (d : ℕ → ℕ) (n : ℕ) :
    (∑ p ∈ frameBlockPairs d n, f p) = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (d i), f (i,j) :=
  Finset.sum_finset_product _ _ _ (fun p => by simp)

private theorem frameStrong_of_cofinal (v : ℕ → M.V) (hv : DenseRange v)
    (W U : ℕ → D) (hW₀ : ∀ n, 0 ≤ W n) (hW₁ : ∀ n, W n ≤ 1)
    (hLower : ∀ n, ∃ k, ∀ l, k ≤ l → U n ≤ W l)
    (hErr : ∀ n j : ℕ, j ≤ n → ‖(1-U (n+1)).val (v j)‖ ≤ 1 / (n+1 : ℝ)) :
    ∀ x : M.V, Tendsto (fun n => (W n).val x) atTop (𝓝 x) := by
  let ε (n : ℕ) : ℝ := 1/(n+1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hDense (j : ℕ) : Tendsto (fun n => (W n).val (v j)) atTop (𝓝 (v j)) := by
    apply Metric.tendsto_atTop.mpr
    intro η hη
    have hSmall : 0 < η^2/(‖v j‖+1) := by positivity
    have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp ht _ hSmall
    let m := max n j
    have hm : ε m < η^2/(‖v j‖+1) := by
      simpa only [Real.dist_eq,sub_zero,abs_of_pos (hε _)] using hn m (le_max_left _ _)
    obtain ⟨k,hk⟩ := hLower (m+1)
    refine ⟨k, fun l hl => ?_⟩
    have hSq := M.norm_sq_apply_le_of_nonneg_le (1-W l) (1-U (m+1)) (sub_nonneg.mpr (hW₁ l))
      (sub_le_self _ (hW₀ l)) (sub_le_sub_left (hk l hl) 1) (v j)
    have hDist : dist ((W l).val (v j)) (v j)^2 ≤ ‖v j‖*ε m := by
      rw [dist_comm,dist_eq_norm]
      exact hSq.trans (mul_le_mul_of_nonneg_left (hErr m j (le_max_right _ _)) (norm_nonneg _))
    have hBound : ‖v j‖*ε m < η^2 := calc
      _ ≤ (‖v j‖+1)*ε m := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hε m).le
      _ < (‖v j‖+1)*(η^2/(‖v j‖+1)) := mul_lt_mul_of_pos_left hm (by positivity)
      _ = _ := by field_simp
    exact lt_of_not_ge (fun h => not_le_of_gt (hDist.trans_lt hBound) (pow_le_pow_left₀ hη.le h 2))
  have hNorm (k : ℕ) : ‖W k‖ ≤ 1 :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg (hW₁ k) (hW₀ k)).trans
      (show ‖(1 : D)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)
  exact M.tendsto_contraction_apply_of_denseRange v hv W hNorm hDense

omit [PartialOrder B] [StarOrderedRing B] in
private theorem frame_step_bound (R A : D) (v : M.V) {ε : ℝ} (hR : ‖R‖ ≤ 1)
    (hv : ‖(star R).val v - A.val ((star R).val v)‖ ≤ ε) :
    ‖(R*(1-A)*star R).val v‖ ≤ ε := by
  let y := (star R).val v
  change ‖R.val (y - A.val y)‖ ≤ ε
  exact ((R.val.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right hR (norm_nonneg _)).trans_eq (one_mul _))).trans hv

theorem exists_countableStrongFrame [SeparableSpace M.V] :
    ∃ w : ℕ → M.V,
      (∀ n, (∑ i ∈ Finset.range n, M.adjointableRankOne (w i) (w i)) ≤ 1) ∧
      ∀ x : M.V, Tendsto (fun n => (∑ i ∈ Finset.range n, M.adjointableRankOne (w i) (w i)).val x) atTop (𝓝 x) := by
  classical
  let v := denseSeq M.V
  let ε (n : ℕ) : ℝ := 1/(n+1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  choose d w hA using fun (n : ℕ) (R : D) => M.exists_finiteFrame_array
    (fun j : Fin (n+1) => (star R).val (v j)) (hε n)
  let A (n : ℕ) (R : D) := ∑ j : Fin (d n R), M.adjointableRankOne (w n R j) (w n R j)
  let step (n : ℕ) (R : D) := R*CFC.sqrt (1-A n R)
  let R : ℕ → D := Nat.rec 1 step
  let U (n : ℕ) : D := 1-R n*star (R n)
  let d' (n : ℕ) := d n (R n)
  let ξ (n : ℕ) (j : Fin (d' n)) := (R n).val (w n (R n) j)
  let z (p : ℕ × ℕ) : M.V := if h : p.2 < d' p.1 then ξ p.1 ⟨p.2,h⟩ else 0
  let f (p : ℕ × ℕ) : D := M.adjointableRankOne (z p) (z p)
  let frames (k : ℕ) := z (Nat.unpair k)
  let W (k : ℕ) : D := ∑ i ∈ Finset.range k, f (Nat.unpair i)
  have hR (n : ℕ) : ‖R n‖ ≤ 1 := by
    induction n with
    | zero => exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      let q := CFC.sqrt (1-A n (R n))
      have hq : ‖q‖ ≤ 1 := by
        unfold q
        rw [CFC.norm_sqrt _ (sub_nonneg.mpr (hA n (R n)).2.1)]
        exact Real.sqrt_le_one.mpr ((CStarAlgebra.norm_le_norm_of_le_of_nonneg
          (sub_le_self _ (hA n (R n)).1) (sub_nonneg.mpr (hA n (R n)).2.1)).trans
            (show ‖(1 : D)‖ ≤ 1 from ContinuousLinearMap.norm_id_le))
      change ‖R n*q‖ ≤ _
      exact (norm_mul_le _ _).trans ((mul_le_mul ih hq (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hU₁ (n : ℕ) : U n ≤ 1 := sub_le_self _ (mul_star_self_nonneg _)
  have hIncrement (n : ℕ) : U (n+1) = U n+(R n)*A n (R n)*star (R n) := by
    let q := CFC.sqrt (1-A n (R n))
    have hq : star q = q := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
    have hq₂ : q*q = 1-A n (R n) := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr (hA n (R n)).2.1)
    change 1-(R n*q)*star (R n*q) = 1-R n*star (R n)+R n*A n (R n)*star (R n)
    rw [star_mul,hq,show (R n*q)*(q*star (R n)) = R n*(q*q)*star (R n) by noncomm_ring,hq₂]
    noncomm_ring
  have hBlock (n : ℕ) : R n*A n (R n)*star (R n) = ∑ j ∈ Finset.range (d' n), f (n,j) := by
    change (R n*(∑ j : Fin (d' n), M.adjointableRankOne (w n (R n) j) (w n (R n) j)))*star (R n) = _
    rw [Finset.mul_sum,Finset.sum_mul]
    simp_rw [M.adjointableRankOne_conjugate]
    calc
      _ = ∑ j : Fin (d' n), f (n,j.val) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [f,z,ξ,j.isLt]
      _ = _ := Fin.sum_univ_eq_sum_range (fun j => f (n,j)) (d' n)
  have hPrefix (n : ℕ) : U n = ∑ p ∈ frameBlockPairs d' n, f p := by
    rw [sum_frameBlockPairs]
    induction n with
    | zero => simp [U,R]
    | succ n ih => rw [hIncrement,hBlock,ih,Finset.sum_range_succ]
  have hF (p : ℕ × ℕ) : 0 ≤ f p := M.adjointableRankOne_self_nonneg _
  have hW₀ (k : ℕ) : 0 ≤ W k := Finset.sum_nonneg (fun i _ => hF (Nat.unpair i))
  have hW₁ (k : ℕ) : W k ≤ 1 := by
    let Dk := (Finset.range k).map frameUnpair
    let Rk := frameBlockPairs d' k
    have hEq : (∑ i ∈ Dk ∩ Rk, f i) = ∑ i ∈ Dk, f i := by
      refine Finset.sum_subset Finset.inter_subset_left fun p hp hp' => ?_
      have hFirst : p.1 < k := by
        have hpA := (mem_unpairPrefix k p).mp hp
        have h := Nat.add_le_pair p.1 p.2
        omega
      have hSecond : ¬p.2 < d' p.1 := fun h => hp' (Finset.mem_inter.mpr ⟨hp,(mem_frameBlockPairs d' k p).mpr ⟨hFirst,h⟩⟩)
      have hz : z p = 0 := by simp [z,hSecond]
      change M.adjointableRankOne (z p) (z p) = 0
      rw [hz]
      apply Subtype.ext
      change M.rankOne 0 0 = 0
      apply ContinuousLinearMap.ext
      intro y
      simp only [M.rankOne_apply,M.inner_zero_left,map_zero,zero_apply]
    calc
      W k = ∑ i ∈ Dk, f i := sum_unpairPrefix M f k
      _ = ∑ i ∈ Dk ∩ Rk, f i := hEq.symm
      _ ≤ ∑ i ∈ Rk, f i := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ => hF i
      _ = U k := (hPrefix k).symm
      _ ≤ 1 := hU₁ k
  have hLower (n : ℕ) : ∃ k, ∀ l, k ≤ l → U n ≤ W l := by
    let F := frameBlockPairs d' n
    let k := F.sup (fun p => Nat.pair p.1 p.2)+1
    refine ⟨k,fun l hkl => ?_⟩
    have hInc : F ⊆ (Finset.range l).map frameUnpair := fun p hp =>
      (mem_unpairPrefix l p).mpr ((Nat.lt_succ_of_le (Finset.le_sup (f := fun p => Nat.pair p.1 p.2) hp)).trans_le hkl)
    change U n ≤ ∑ i ∈ Finset.range l, f (Nat.unpair i)
    rw [hPrefix,sum_unpairPrefix]
    exact Finset.sum_le_sum_of_subset_of_nonneg hInc fun p _ _ => hF p
  have hErr (n j : ℕ) (hj : j ≤ n) : ‖(1-U (n+1)).val (v j)‖ ≤ ε n := by
    have hE : 1-U (n+1) = R n*(1-A n (R n))*star (R n) := by
      rw [hIncrement, sub_add_eq_sub_sub, mul_sub, mul_one, sub_mul]
      change 1-(1-R n*star (R n)) - _ = _
      rw [sub_sub_cancel]
    rw [hE]
    exact M.frame_step_bound (R n) (A n (R n)) (v j) (hR n)
      ((hA n (R n)).2.2 ⟨j,Nat.lt_succ_of_le hj⟩).le
  exact ⟨frames,hW₁,M.frameStrong_of_cofinal v (denseRange_denseSeq _) W U
    hW₀ hW₁ hLower hErr⟩

end Bost.Analytic.HilbertModule
