module

public import Bost.Amenable.HigsonKasparovWeightEquivariance
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

def adaptiveBound (J j : ℕ) : ℝ := if J ≤ j then adaptiveTolerance j else 1

theorem adaptiveBound_nonneg (J j : ℕ) : 0 ≤ adaptiveBound J j := by
  unfold adaptiveBound
  split_ifs
  · exact (adaptiveTolerance_pos j).le
  · exact zero_le_one

theorem summable_adaptiveBound (J : ℕ) : Summable (adaptiveBound J) := by
  rw [← summable_nat_add_iff J]
  simp only [adaptiveBound,show ∀ i : ℕ, J ≤ i+J from fun i => Nat.le_add_left J i,ite_eq_left]
  exact (summable_nat_add_iff J).mpr summable_adaptiveTolerance

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H] [CompleteSpace H]
  [Group G] [TopologicalSpace G] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle) (K : CompactExhaustion G)

omit [CompleteSpace H] in
theorem norm_adaptedLinearTail_uniform (J j : ℕ) (g : G) (hg : g ∈ K J) :
    let n := adaptedN A hlinear hcocycle K
    ‖affineLinearTail A (n j) (n (j+1)) g‖ ≤ adaptiveBound J j := by
  let n := adaptedN A hlinear hcocycle K
  rw [adaptiveBound]
  split_ifs with h
  · exact (adaptedExhaustion_succ A hlinear hcocycle K j).2.2 g (K.subset h hg)
  · change ‖(finiteTail H (n (j+1)))*(adaptedLinearOp A g)*finiteProjection H (n j)‖ ≤ 1
    refine (norm_mul_le _ _).trans ?_
    have h₁ : ‖finiteTail H (n (j+1))*adaptedLinearOp A g‖ ≤ 1 :=
      (norm_mul_le _ _).trans (by
        exact (mul_le_mul (finiteTail_norm_le H _) (LinearIsometry.norm_toContinuousLinearMap_le (A.linear g).toLinearIsometry)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    exact (mul_le_mul h₁ (finiteProjection_norm_le H _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem norm_adaptedForwardError_uniform (J j : ℕ) (g : G) (hg : g ∈ K J) :
    let n := adaptedN A hlinear hcocycle K
    ‖forwardProjectionError H n (adaptedLinearOp A g) j‖ ≤ adaptiveBound J (j+1)+adaptiveBound J j := by
  let n := adaptedN A hlinear hcocycle K
  exact (forwardProjectionError_norm H n (adaptedExhaustion_strictMono A hlinear hcocycle K).monotone
    (adaptedLinearOp A g) j).trans (add_le_add (norm_adaptedLinearTail_uniform A hlinear hcocycle K J (j+1) g hg)
      (norm_adaptedLinearTail_uniform A hlinear hcocycle K J j g hg))

theorem adaptedForwardError_tsum_uniform (J : ℕ) (g : G) (hg : g ∈ K J) :
    let n := adaptedN A hlinear hcocycle K
    (∑' j, ‖forwardProjectionError H n (adaptedLinearOp A g) j‖) ≤
      ∑' j, (adaptiveBound J (j+1)+adaptiveBound J j) :=
  (summable_adaptedForwardError A hlinear hcocycle K g).tsum_le_tsum
    (fun j => norm_adaptedForwardError_uniform A hlinear hcocycle K J j g hg)
    (((summable_nat_add_iff 1).mpr (summable_adaptiveBound J)).add (summable_adaptiveBound J))

theorem norm_adaptedCommutator_uniform (J : ℕ) (g : G) (hg : g ∈ K J) (hg' : g⁻¹ ∈ K J) :
    ‖adaptedCommutator A hlinear hcocycle K g‖ ≤ 2+2*(∑' j, (adaptiveBound J (j+1)+adaptiveBound J j)) := by
  let B := 2+2*(∑' j, (adaptiveBound J (j+1)+adaptiveBound J j))
  let C := adaptedCommutator A hlinear hcocycle K g
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact add_nonneg (by norm_num) (mul_nonneg (by norm_num)
      (tsum_nonneg fun j => add_nonneg (adaptiveBound_nonneg J _) (adaptiveBound_nonneg J _)))
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro x
  have hc : IsClosed {y : H | ‖C y‖ ≤ B*‖y‖} :=
    isClosed_le C.continuous.norm (continuous_const.mul continuous_norm)
  apply hc.closure_subset_iff.mpr _ (dense_weightCore H _ (adaptedHt A hlinear hcocycle K) x)
  intro y hy
  change ‖C y‖ ≤ B*‖y‖
  have h := norm_adaptedCoreCommutator_sum_bound A hlinear hcocycle K g ⟨y,hy⟩
  rw [← adaptedCommutator_core] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [adaptedLinearOp_star A g]
  have hU := LinearIsometry.norm_toContinuousLinearMap_le (A.linear g).toLinearIsometry
  have h₁ := adaptedForwardError_tsum_uniform A hlinear hcocycle K J g hg
  have h₂ := adaptedForwardError_tsum_uniform A hlinear hcocycle K J g⁻¹ hg'
  change ‖adaptedLinearOp A g‖ ≤ 1 at hU
  dsimp only [B]
  linarith

variable [IsTopologicalGroup G]

theorem norm_adaptedCommutator_on_compact {L : Set G} (hL : IsCompact L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ L, ‖adaptedCommutator A hlinear hcocycle K g‖ ≤ C := by
  obtain ⟨J,hJ⟩ := K.exists_superset_of_isCompact (hL.union (hL.image continuous_inv))
  refine ⟨2+2*(∑' j, (adaptiveBound J (j+1)+adaptiveBound J j)),?_ ,?_⟩
  · exact add_nonneg (by norm_num) (mul_nonneg (by norm_num)
      (tsum_nonneg fun j => add_nonneg (adaptiveBound_nonneg J _) (adaptiveBound_nonneg J _)))
  · intro g hg
    exact norm_adaptedCommutator_uniform A hlinear hcocycle K J g
      (hJ (Or.inl hg)) (hJ (Or.inr ⟨g,hg,rfl⟩))

omit [IsTopologicalGroup G] in
theorem continuousOn_weightTail_sum (J : ℕ) (x : H) (j : ℕ)
    (hx : x ∈ denseFiniteSpan H (adaptedN A hlinear hcocycle K j)) :
    let n := adaptedN A hlinear hcocycle K
    ContinuousOn (fun g => ∑' k, finiteTail H (n k) (A.linear g x)) (K J) := by
  let n := adaptedN A hlinear hcocycle K
  let b (k : ℕ) := if j+1 ≤ k then adaptiveBound J (k-1)*‖x‖ else ‖x‖
  have hb : Summable b := by
    rw [← summable_nat_add_iff (j+1)]
    have he (i : ℕ) : b (i+(j+1)) = adaptiveBound J (i+j)*‖x‖ := by
      simp only [b,ite_eq_left (by omega : j+1 ≤ i+(j+1)),show i+(j+1)-1=i+j from by omega]
    simp only [he]
    exact ((summable_nat_add_iff j).mpr (summable_adaptiveBound J)).mul_right ‖x‖
  apply continuousOn_tsum (fun k => ((finiteTail H (n k)).continuous.comp (hlinear x)).continuousOn) hb
  intro k g hg
  simp only [b]
  split_ifs with hk
  · have hP : finiteProjection H (n (k-1)) x = x :=
      finiteProjection_self H _ x (denseFiniteSpan_mono H
        ((adaptedExhaustion_strictMono A hlinear hcocycle K).monotone (by omega)) hx)
    have he := (affineLinearTail A (n (k-1)) (n (k-1+1)) g).le_opNorm x
    change ‖finiteTail H (n (k-1+1)) (A.linear g (finiteProjection H (n (k-1)) x))‖ ≤ _ at he
    rw [hP,show k-1+1=k from by omega] at he
    have hb' : ‖affineLinearTail A (n (k-1)) (n (k-1+1)) g‖ ≤ adaptiveBound J (k-1) :=
      norm_adaptedLinearTail_uniform A hlinear hcocycle K J (k-1) g hg
    rw [show k-1+1=k from by omega] at hb'
    exact he.trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg x))
  · exact ((finiteTail H (n k)).le_opNorm _).trans (by
      rw [(A.linear g).norm_map]
      exact (mul_le_mul_of_nonneg_right (finiteTail_norm_le H _) (norm_nonneg x)).trans_eq (one_mul _))

omit [IsTopologicalGroup G] in
theorem continuous_adaptedCommutator_core (x : weightCore H (adaptedN A hlinear hcocycle K)) :
    Continuous fun g => adaptedCommutator A hlinear hcocycle K g x := by
  let n := adaptedN A hlinear hcocycle K
  let ht := adaptedHt A hlinear hcocycle K
  let T := adaptedWeight H n ht
  obtain ⟨j,hj⟩ := (weightCore_mem H n (adaptedExhaustion_strictMono A hlinear hcocycle K).monotone x).mp x.property
  have he (g : G) : adaptedCommutator A hlinear hcocycle K g x =
      (∑' k, finiteTail H (n k) (A.linear g x))-A.linear g (T (adaptedCoreInclusion A hlinear hcocycle K x)) := by
    rw [adaptedCommutator_core]
    have hs := summable_adaptedLinear_finite_span A hlinear hcocycle K g j x hj
    have h := adaptedWeight_from_tail_sum H n (adaptedExhaustion_strictMono A hlinear hcocycle K).monotone rfl ht _ hs
    have hx : adaptedLinearCore A hlinear hcocycle K g x =
      ⟨A.linear g x,adaptedWeight_of_summable_tail H n (adaptedExhaustion_strictMono A hlinear hcocycle K).monotone rfl ht _ hs⟩ := Subtype.ext rfl
    change T (adaptedLinearCore A hlinear hcocycle K g x)-A.linear g (T (adaptedCoreInclusion A hlinear hcocycle K x)) = _
    rw [hx,h]
  simp only [he]
  apply Continuous.sub _ (hlinear _)
  apply continuous_iff_continuousAt.mpr
  intro g
  obtain ⟨J,hJ⟩ := K.exists_mem_nhds g
  exact (continuousOn_weightTail_sum A hlinear hcocycle K J x j hj g (mem_of_mem_nhds hJ)).continuousAt hJ

theorem continuous_adaptedCommutator (x : H) :
    Continuous fun g => adaptedCommutator A hlinear hcocycle K g x := by
  let n := adaptedN A hlinear hcocycle K
  let ht := adaptedHt A hlinear hcocycle K
  let C := adaptedCommutator A hlinear hcocycle K
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨J,hJ⟩ := K.exists_mem_nhds g
  obtain ⟨M,hM,hbound⟩ := norm_adaptedCommutator_on_compact A hlinear hcocycle K (K.isCompact J)
  obtain ⟨y,hy,hdist⟩ := (dense_weightCore H n ht).exists_dist_lt x (show 0 < ε/(4*(M+1)) from by positivity)
  let v : weightCore H n := ⟨y,hy⟩
  have h := (continuous_adaptedCommutator_core A hlinear hcocycle K v).continuousAt (x:=g)
  have hn : ∀ᶠ t in 𝓝 g, dist (C t y) (C g y) < ε/2 := Metric.tendsto_nhds.mp h.tendsto (ε/2) (half_pos hε)
  have hg := mem_of_mem_nhds hJ
  have he (t : G) (ht' : t ∈ K J) : dist (C t x) (C t y) < ε/4 := by
    rw [dist_eq_norm,← map_sub]
    calc
      _ ≤ M*‖x-y‖ := (C t).le_of_opNorm_le (hbound t ht') _
      _ ≤ (M+1)*‖x-y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < ε/4 := by
        rw [← dist_eq_norm]
        have hh := (lt_div_iff₀ (by positivity : 0 < 4*(M+1))).mp hdist
        nlinarith
  filter_upwards [hJ,hn] with t ht' ht''
  change dist (C t x) (C g x) < ε
  calc
    _ ≤ dist (C t x) (C t y)+dist (C t y) (C g y)+dist (C g y) (C g x) := dist_triangle4 _ _ _ _
    _ < ε := by
      rw [dist_comm (C g y) (C g x)]
      linarith [he t ht',he g hg,ht'']

end Bost.Amenable.HigsonKasparov
