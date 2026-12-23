module

public import Bost.Analytic.HilbertModuleDominatedLimit
public import Bost.Analytic.KasparovCompactIdeal
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section
open Filter
open scoped Topology CStarAlgebra

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M : HilbertModule ℂ B)

local notation "D" => M.adjointable
local notation "J" => M.compactIdeal
local instance technicalCombinationOrder : PartialOrder D := CStarAlgebra.spectralOrder D
local instance technicalCombinationStarOrderedRing : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D


omit [PartialOrder B] [StarOrderedRing B] in
theorem sqrt_mem_compactIdeal {a : D} (ha : a ∈ J) (ha₀ : 0 ≤ a) : CFC.sqrt a ∈ J := by
  let x := CFC.sqrt a
  have hx : star x = x := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hx₂ : x*x = a := CFC.sqrt_mul_sqrt_self _ ha₀
  change x ∈ (J : Set D)
  have hClosed : IsClosed (J : Set D) := M.compactClosedStarIdeal.isClosed
  rw [← hClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hPos : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨u,hu,hu₀,hu₁,hApprox,_⟩ := M.exists_quasicentralCompactContraction ∅ {a}
    (fun b hb => (Finset.mem_singleton.mp hb).symm ▸ (M.mem_compactIdeal a).mp ha) hPos
  let y : D := u*x
  have hy : y ∈ J := (M.compactIdeal).mul_mem_right _ _ ((M.mem_compactIdeal u).mpr hu)
  have hApprox' : ‖(1-u)*a‖ ≤ ε ^ 2 / 2 := by
    rw [sub_mul, one_mul]
    exact hApprox a (Finset.mem_singleton_self a)
  have hOne : ‖(1-u : D)‖ ≤ 1 :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_le_self _ hu₀) (sub_nonneg.mpr hu₁)).trans
      (show ‖(1 : D)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)
  have hEq : (x-y)*star (x-y) = ((1-u)*a)*(1-u) := by
    have h : x-y = (1-u)*x := by unfold y; rw [sub_mul, one_mul]
    have huS : star u = u := (IsSelfAdjoint.of_nonneg hu₀).star_eq
    rw [h,star_mul,hx,star_sub,star_one,huS,← hx₂]
    noncomm_ring
  have hNorm : ‖x-y‖^2 ≤ ε^2/2 := calc
    _ = ‖(x-y)*star (x-y)‖ := by rw [pow_two, CStarRing.norm_self_mul_star]
    _ = ‖((1-u)*a)*(1-u)‖ := congrArg norm hEq
    _ ≤ ‖(1-u)*a‖ * ‖1-u‖ := norm_mul_le _ _
    _ ≤ ε^2/2 := (mul_le_mul hApprox' hOne (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  refine ⟨y,hy,?_⟩
  rw [dist_eq_norm]
  by_contra! hbad
  have hε₂ : ε^2 ≤ ‖x-y‖^2 := pow_le_pow_left₀ hε.le hbad 2
  nlinarith

omit [PartialOrder B] [StarOrderedRing B] in
private theorem cauchySeq_partialProduct (R : ℕ → D) (b : D) (h : Summable fun n => ‖R n*b‖) :
    CauchySeq fun n => (∑ i ∈ Finset.range n, R i)*b := by
  have ht := (Summable.of_norm h).hasSum.tendsto_sum_nat
  have he : (fun n => (∑ i ∈ Finset.range n, R i)*b) =
      fun n => ∑ i ∈ Finset.range n, R i*b := funext (fun n => Finset.sum_mul ..)
  rw [he]
  exact ht.cauchySeq

omit [PartialOrder B] [StarOrderedRing B] in
private theorem cauchySeq_partialCommutator (R : ℕ → D) (b : D)
    (h : Summable fun n => ‖R n*b-b*R n‖) :
    CauchySeq fun n => (∑ i ∈ Finset.range n, R i)*b-b*(∑ i ∈ Finset.range n, R i) := by
  have ht := (Summable.of_norm h).hasSum.tendsto_sum_nat
  have he : (fun n => (∑ i ∈ Finset.range n, R i)*b-b*(∑ i ∈ Finset.range n, R i)) =
      fun n => ∑ i ∈ Finset.range n, (R i*b-b*R i) := by
    funext n
    rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [he]
  exact ht.cauchySeq

omit [PartialOrder B] [StarOrderedRing B] in
private theorem technicalCombination_nonneg (a b : D) (ha : star a = a) (hb : ‖b‖ ≤ 1)
    (h : b+a=1) : 0 ≤ a := by
  have he : a = 1-b := eq_sub_of_add_eq (by rw [add_comm,h])
  have hbS : IsSelfAdjoint b := by
    rw [show b = 1-a from eq_sub_of_add_eq h]
    exact (show IsSelfAdjoint (1 : D) from star_one D).sub ha
  have hb1 : b ≤ (1:D) := (IsSelfAdjoint.le_algebraMap_norm_self b hbS).trans
    (by simpa only [map_one] using (algebraMap_mono D) hb)
  rw [he]
  exact sub_nonneg.mpr hb1

theorem exists_technicalCombination_with_strongSums (U E : ℕ → D) (hzero : U 0 = 0)
    (hUin : ∀ n, U n ∈ J) (hMono : Monotone U) (hU₁ : ∀ n, U n ≤ 1)
    (hE : ∀ n, 0 ≤ E n ∧ E n ≤ 1) (hU : ∀ x, Tendsto (fun n => (U n).val x) atTop (𝓝 x)) :
    let w (n : ℕ) := CFC.sqrt (U (n+1) - U n)
    let r (n : ℕ) := w n * E n * w n
    let s (n : ℕ) := w n * (1-E n) * w n
    ∃ m k : D, 0 ≤ m ∧ 0 ≤ k ∧ m+k = 1 ∧
      (∀ a : D, Summable (fun n => ‖s n*a‖) → k*a ∈ J) ∧
      (∀ b : D, Summable (fun n => ‖r n*b‖) → m*b ∈ J) ∧
      (∀ c : D, Summable (fun n => ‖r n*c-c*r n‖) → m*c-c*m ∈ J) ∧
      (∀ x, Tendsto (fun n => (∑ i ∈ Finset.range n,r i).val x) atTop (𝓝 (m.val x))) ∧
      (∀ x, Tendsto (fun n => (∑ i ∈ Finset.range n,s i).val x) atTop (𝓝 (k.val x))) := by
  let w (n : ℕ) := CFC.sqrt (U (n+1) - U n)
  let r (n : ℕ) := w n * E n * w n
  let s (n : ℕ) := w n * (1-E n) * w n
  let S (n : ℕ) := ∑ i ∈ Finset.range n, r i
  let T (n : ℕ) := ∑ i ∈ Finset.range n, s i
  have hUc x := (hU x).cauchySeq
  obtain ⟨m,hm,hm₁,hm₂⟩ := M.exists_strongLimit_of_sqrtIncrements U E hzero hMono hU₁ hE hUc
  have hEc (n : ℕ) : 0 ≤ 1-E n ∧ 1-E n ≤ 1 := ⟨sub_nonneg.mpr (hE n).2,sub_le_self _ (hE n).1⟩
  obtain ⟨k,hk,hk₁,hk₂⟩ := M.exists_strongLimit_of_sqrtIncrements U (fun n => 1-E n)
    hzero hMono hU₁ hEc hUc
  have hsum (n : ℕ) : S n + T n = U n := by
    induction n with
    | zero => simp [S,T,hzero]
    | succ n ih =>
        have h := CFC.sqrt_mul_sqrt_self (U (n+1)-U n) (sub_nonneg.mpr (hMono (Nat.le_succ n)))
        change w n*w n = U (n+1)-U n at h
        have hr : r n + s n = w n*w n := by unfold r s; noncomm_ring
        rw [show S (n+1) = S n+r n from Finset.sum_range_succ r n,
          show T (n+1) = T n+s n from Finset.sum_range_succ s n]
        calc
          _ = (S n+T n) + (r n+s n) := by abel
          _ = U (n+1) := by rw [ih,hr,h]; abel
  have hmk : m+k = 1 := by
    apply Subtype.ext
    ext x
    have hL : Tendsto (fun n => (S n+T n).val x) atTop (𝓝 ((m+k).val x)) := (hm₂ x).add (hk₂ x)
    exact tendsto_nhds_unique hL ((hU x).congr (fun n => congrArg (fun z : D => z.val x) (hsum n).symm))
  have hrK (n : ℕ) : r n ∈ J := by
    have hw := M.sqrt_mem_compactIdeal ((M.compactIdeal).sub_mem (hUin (n+1)) (hUin n))
      (sub_nonneg.mpr (hMono (Nat.le_succ n)))
    exact (M.compactIdeal).mul_mem_right _ _ ((M.compactIdeal).mul_mem_right _ _ hw)
  have hsK (n : ℕ) : s n ∈ J := by
    have hw := M.sqrt_mem_compactIdeal ((M.compactIdeal).sub_mem (hUin (n+1)) (hUin n))
      (sub_nonneg.mpr (hMono (Nat.le_succ n)))
    exact (M.compactIdeal).mul_mem_right _ _ ((M.compactIdeal).mul_mem_right _ _ hw)
  have hSK (n : ℕ) : S n ∈ J := sum_mem (fun i _ => hrK i)
  have hTK (n : ℕ) : T n ∈ J := sum_mem (fun i _ => hsK i)
  refine ⟨m,k,M.technicalCombination_nonneg m k hm hk₁ (by rw [add_comm,hmk]),M.technicalCombination_nonneg k m hk hm₁ hmk,hmk,?_⟩
  refine ⟨fun a ha => (M.mem_compactIdeal _).mpr (M.strongLimit_mul_mem_compact T k a hk₂
    (fun n => (M.mem_compactIdeal _).mp ((M.compactIdeal).mul_mem_right _ _ (hTK n)))
    (M.cauchySeq_partialProduct s a ha)), ?_⟩
  refine ⟨fun b hb => (M.mem_compactIdeal _).mpr (M.strongLimit_mul_mem_compact S m b hm₂
    (fun n => (M.mem_compactIdeal _).mp ((M.compactIdeal).mul_mem_right _ _ (hSK n)))
    (M.cauchySeq_partialProduct r b hb)), ?_⟩
  refine ⟨fun c hc => (M.mem_compactIdeal _).mpr (M.strongLimit_commutator_mem_compact S m c hm₂
    (fun n => (M.mem_compactIdeal _).mp ((M.compactIdeal).sub_mem
      ((M.compactIdeal).mul_mem_right _ _ (hSK n)) ((M.compactIdeal).mul_mem_left _ _ (hSK n))))
    (M.cauchySeq_partialCommutator r c hc)),hm₂,hk₂⟩

theorem exists_technicalCombination (U E : ℕ → D) (hzero : U 0 = 0)
    (hUin : ∀ n, U n ∈ J) (hMono : Monotone U) (hU₁ : ∀ n, U n ≤ 1)
    (hE : ∀ n, 0 ≤ E n ∧ E n ≤ 1) (hU : ∀ x, Tendsto (fun n => (U n).val x) atTop (𝓝 x)) :
    let w (n : ℕ) := CFC.sqrt (U (n+1) - U n)
    let r (n : ℕ) := w n * E n * w n
    let s (n : ℕ) := w n * (1-E n) * w n
    ∃ m k : D, 0 ≤ m ∧ 0 ≤ k ∧ m+k = 1 ∧
      (∀ a : D, Summable (fun n => ‖s n*a‖) → k*a ∈ J) ∧
      (∀ b : D, Summable (fun n => ‖r n*b‖) → m*b ∈ J) ∧
      (∀ c : D, Summable (fun n => ‖r n*c-c*r n‖) → m*c-c*m ∈ J) := by
  obtain ⟨m,k,hm,hk,hSum,ha,hb,hc,_,_⟩ := M.exists_technicalCombination_with_strongSums U E hzero hUin hMono hU₁ hE hU
  exact ⟨m,k,hm,hk,hSum,ha,hb,hc⟩

omit [PartialOrder B] [StarOrderedRing B] in
theorem norm_mul_sqrtIncrement_sq_le (a u v : D) (huv : u ≤ v) (hv : v ≤ 1) :
    ‖a * CFC.sqrt (v-u)‖^2 ≤ ‖a‖ * ‖(1-u)*star a‖ := by
  let q := CFC.sqrt (v-u)
  have hq : star q = q := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hq₂ : q*q = v-u := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr huv)
  have hEq : a*q*star (a*q) = a*(v-u)*star a := by
    rw [star_mul,hq,mul_assoc,← mul_assoc q q,hq₂,← mul_assoc]
  have hOrd : a*(v-u)*star a ≤ a*(1-u)*star a :=
    star_right_conjugate_le_conjugate (sub_le_sub_right hv u) a
  have hPos : 0 ≤ a*(v-u)*star a := star_right_conjugate_nonneg (sub_nonneg.mpr huv) a
  calc
    _ = ‖a*q*star (a*q)‖ := by rw [pow_two, CStarRing.norm_self_mul_star]
    _ = ‖a*(v-u)*star a‖ := congrArg norm hEq
    _ ≤ ‖a*(1-u)*star a‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hOrd hPos
    _ ≤ _ := by rw [mul_assoc]; exact norm_mul_le _ _

omit [PartialOrder B] [StarOrderedRing B] in
private theorem norm_mul_of_left_contraction (a b : D) (ha : ‖a‖ ≤ 1) : ‖a*b‖ ≤ ‖b‖ :=
  (norm_mul_le a b).trans ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_eq (one_mul _))

omit [PartialOrder B] [StarOrderedRing B] in
private theorem norm_mul_of_right_contraction (a b : D) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ ‖a‖ :=
  (norm_mul_le a b).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_one _))

omit [PartialOrder B] [StarOrderedRing B] in
theorem norm_conjugate_mul_le (q e b : D) (hq : ‖q‖ ≤ 1) (he : ‖e‖ ≤ 1) :
    ‖(q*e*q)*b‖ ≤ ‖e*b*q‖ + ‖q*b-b*q‖ := by
  have hx : (q*e*q)*b = q*(e*b*q) + q*(e*(q*b-b*q)) := by noncomm_ring
  rw [hx]
  exact (norm_add_le _ _).trans (add_le_add (M.norm_mul_of_left_contraction _ _ hq)
    ((M.norm_mul_of_left_contraction _ _ hq).trans (M.norm_mul_of_left_contraction _ _ he)))

omit [PartialOrder B] [StarOrderedRing B] in
theorem norm_conjugate_commutator_le (q e b : D) (hq : ‖q‖ ≤ 1) (he : ‖e‖ ≤ 1) :
    ‖(q*e*q)*b-b*(q*e*q)‖ ≤ ‖q*b-b*q‖ + ‖e*b-b*e‖ + ‖q*b-b*q‖ := by
  have hx : (q*e*q)*b-b*(q*e*q) =
      q*(e*(q*b-b*q)) + q*((e*b-b*e)*q) + ((q*b-b*q)*e)*q := by noncomm_ring
  rw [hx]
  have h₁ := (M.norm_mul_of_left_contraction q _ hq).trans (M.norm_mul_of_left_contraction e (q*b-b*q) he)
  have h₂ := (M.norm_mul_of_left_contraction q _ hq).trans (M.norm_mul_of_right_contraction (e*b-b*e) q hq)
  have h₃ := (M.norm_mul_of_right_contraction ((q*b-b*q)*e) q hq).trans
    (M.norm_mul_of_right_contraction (q*b-b*q) e he)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (add_le_add (add_le_add h₁ h₂) h₃)

end Bost.Analytic.HilbertModule
