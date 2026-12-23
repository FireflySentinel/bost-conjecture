module

public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

@[expose] public section

noncomputable section
open Filter
open scoped Topology CStarAlgebra

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M : HilbertModule ℂ B)

local notation "D" => M.adjointable
local instance dominatedLimitOrder : PartialOrder D := CStarAlgebra.spectralOrder D
local instance dominatedLimitStarOrderedRing : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D

theorem inner_apply_nonneg_of_nonneg (T : D) (hT : 0 ≤ T) (x : M.V) :
    0 ≤ M.inner x (T.val x) := by
  let S := CFC.sqrt T
  have hS : star S = S := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)).star_eq
  have hmul : S*S = T := CFC.sqrt_mul_sqrt_self T hT
  have h := M.isAdjoint_star S x (S.val x)
  rw [hS] at h
  change M.inner (S.val x) (S.val x) = M.inner x ((S*S).val x) at h
  rw [hmul] at h
  obtain ⟨b,hb⟩ := M.inner_positive (S.val x)
  rw [← h,hb]
  exact star_mul_self_nonneg b

private theorem inner_apply_mono (S T : D) (h : S ≤ T) (x : M.V) :
    M.inner x (S.val x) ≤ M.inner x (T.val x) := by
  exact sub_nonneg.mp (by
    simpa only [show (T-S).val x = T.val x-S.val x from rfl, M.inner_sub_right] using
      M.inner_apply_nonneg_of_nonneg (T-S) (sub_nonneg.mpr h) x)

theorem norm_sq_apply_le_of_nonneg_le (S T : D) (hS : 0 ≤ S) (hOne : S ≤ 1) (hST : S ≤ T)
    (x : M.V) : ‖S.val x‖ ^ 2 ≤ ‖x‖ * ‖T.val x‖ := by
  have hComm : Commute S (1-S) := (Commute.one_right S).sub_right (Commute.refl S)
  have hSq : S*S ≤ S := sub_nonneg.mp (by
    simpa only [mul_sub, mul_one] using hComm.mul_nonneg hS (sub_nonneg.mpr hOne))
  have hAdj := M.isAdjoint_star S x (S.val x)
  rw [(IsSelfAdjoint.of_nonneg hS).star_eq] at hAdj
  calc
    _ = ‖M.inner x ((S*S).val x)‖ := (M.inner_norm (S.val x)).symm.trans (congrArg norm hAdj)
    _ ≤ ‖M.inner x (T.val x)‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (M.inner_apply_mono _ _ (hSq.trans hST) x)
      (M.inner_apply_nonneg_of_nonneg _ ((Commute.refl S).mul_nonneg hS hS) x)
    _ ≤ _ := M.inner_bound _ _

private theorem cauchySeq_dominatedPositive (S U : ℕ → D) (hS : ∀ n, 0 ≤ S n ∧ S n ≤ 1)
    (hDom : ∀ n m, n ≤ m → 0 ≤ S m - S n ∧ S m - S n ≤ U m - U n)
    (hU : ∀ x, CauchySeq fun n => (U n).val x) (x : M.V) :
    CauchySeq fun n => (S n).val x := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let δ := ε ^ 2 / (‖x‖ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hU x) δ hδ
  refine ⟨N, fun m hm n hn => ?_⟩
  wlog hmn : n ≤ m generalizing m n
  · rw [dist_comm]
    exact this n hn m hm (le_of_not_ge hmn)
  have h₀ : S m - S n ≤ 1 := (sub_le_self _ (hS n).1).trans (hS m).2
  have h := M.norm_sq_apply_le_of_nonneg_le (S m - S n) (U m - U n) (hDom n m hmn).1 h₀
    (hDom n m hmn).2 x
  have h' : dist ((S m).val x) ((S n).val x) ^ 2 ≤ ‖x‖ * dist ((U m).val x) ((U n).val x) := by
    rw [dist_eq_norm,dist_eq_norm]
    exact h
  have hb : (‖x‖ + 1) * dist ((U m).val x) ((U n).val x) < ε ^ 2 := calc
    _ < (‖x‖ + 1) * δ := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
    _ = _ := by unfold δ; field_simp
  have hl := h'.trans_lt ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans_lt hb)
  nlinarith [dist_nonneg (x := (S m).val x) (y := (S n).val x)]

theorem exists_strongLimit_of_dominatedPositive (S U : ℕ → D) (hS : ∀ n, 0 ≤ S n ∧ S n ≤ 1)
    (hDom : ∀ n m, n ≤ m → 0 ≤ S m - S n ∧ S m - S n ≤ U m - U n)
    (hU : ∀ x, CauchySeq fun n => (U n).val x) :
    ∃ T : D, star T = T ∧ ‖T‖ ≤ 1 ∧ ∀ x, Tendsto (fun n => (S n).val x) atTop (𝓝 (T.val x)) := by
  choose T hT using fun x => cauchySeq_tendsto_of_complete (M.cauchySeq_dominatedPositive S U hS hDom hU x)
  have hBound (n : ℕ) : ‖S n‖ ≤ 1 :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg (hS n).2 (hS n).1).trans
      (show ‖(1 : D)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)
  have hnorm (x : M.V) : ‖T x‖ ≤ 1 * ‖x‖ := le_of_tendsto (hT x).norm
    (Eventually.of_forall fun n => ((S n).val.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hBound n) (norm_nonneg _)))
  let L := ({ toFun := T
              map_add' := fun x y => tendsto_nhds_unique (hT (x+y))
                (by simpa only [map_add] using (hT x).add (hT y))
              map_smul' := fun r x => tendsto_nhds_unique (hT (r • x))
                (by simpa only [map_smul, RingHom.id_apply] using tendsto_const_nhds.smul (hT x)) } : M.V →ₗ[ℂ] M.V).mkContinuous
    1 hnorm
  have hAdj : M.IsAdjoint L L := by
    intro x y
    have h₁ := (M.continuous_inner_left y).continuousAt.tendsto.comp (hT x)
    have h₂ := (M.innerCLM x).continuous.continuousAt.tendsto.comp (hT y)
    exact tendsto_nhds_unique h₁ (h₂.congr (fun n => by
      have h := M.isAdjoint_star (S n) x y
      rw [(IsSelfAdjoint.of_nonneg (hS n).1).star_eq] at h
      exact h.symm))
  let F : D := ⟨L,L,hAdj⟩
  exact ⟨F, Subtype.ext ((M.isAdjoint_star F).unique hAdj),
    ContinuousLinearMap.opNorm_le_bound L zero_le_one hnorm, hT⟩

theorem exists_strongLimit_of_sqrtIncrements (U E : ℕ → D) (hzero : U 0 = 0)
    (hMono : Monotone U) (hU₁ : ∀ n, U n ≤ 1) (hE : ∀ n, 0 ≤ E n ∧ E n ≤ 1)
    (hU : ∀ x, CauchySeq fun n => (U n).val x) :
    let w (n : ℕ) := CFC.sqrt (U (n+1) - U n)
    let S (n : ℕ) := ∑ i ∈ Finset.range n, w i * E i * w i
    ∃ T : D, star T = T ∧ ‖T‖ ≤ 1 ∧ ∀ x, Tendsto (fun n => (S n).val x) atTop (𝓝 (T.val x)) := by
  let Q (n : ℕ) := U (n+1) - U n
  let w (n : ℕ) := CFC.sqrt (Q n)
  let r (n : ℕ) := w n * E n * w n
  let S (n : ℕ) := ∑ i ∈ Finset.range n, r i
  change ∃ T : D, star T = T ∧ ‖T‖ ≤ 1 ∧ ∀ x, Tendsto (fun n => (S n).val x) atTop (𝓝 (T.val x))
  have hQ (n : ℕ) : 0 ≤ Q n := sub_nonneg.mpr (hMono (Nat.le_succ n))
  have hr (n : ℕ) : 0 ≤ r n ∧ r n ≤ Q n := by
    have hw : 0 ≤ w n := CFC.sqrt_nonneg _
    have h := conjugate_le_conjugate_of_nonneg (hE n).2 hw
    rw [mul_one, show w n * w n = Q n from CFC.sqrt_mul_sqrt_self _ (hQ n)] at h
    exact ⟨conjugate_nonneg_of_nonneg (hE n).1 hw,h⟩
  have hDom (n m : ℕ) (h : n ≤ m) : 0 ≤ S m - S n ∧ S m - S n ≤ U m - U n := by
    induction h with
    | refl => simp
    | @step m hm ih =>
        have hS : S (m+1) - S n = (S m - S n) + r m := by
          rw [show S (m+1) = S m + r m from Finset.sum_range_succ r m]
          abel
        have hU : U (m+1) - U n = (U m - U n) + Q m := by unfold Q; abel
        rw [hS,hU]
        exact ⟨add_nonneg ih.1 (hr m).1, add_le_add ih.2 (hr m).2⟩
  refine M.exists_strongLimit_of_dominatedPositive S U ?_ hDom hU
  intro n
  have h := hDom 0 n (Nat.zero_le n)
  change 0 ≤ (S n) - 0 ∧ (S n) - 0 ≤ U n - U 0 at h
  rw [hzero, sub_zero, sub_zero] at h
  exact ⟨h.1,h.2.trans (hU₁ n)⟩

omit [PartialOrder B] [StarOrderedRing B] in
theorem strongLimit_mul_mem_compact (S : ℕ → D) (T b : D)
    (hT : ∀ x, Tendsto (fun n => (S n).val x) atTop (𝓝 (T.val x)))
    (hK : ∀ n, (S n*b).val ∈ M.compactOperators) (hNorm : CauchySeq fun n => S n*b) :
    (T*b).val ∈ M.compactOperators := by
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hNorm
  have haK : a.val ∈ M.compactOperators :=
    M.isClosed_compactOperators.mem_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp ha)
      (Eventually.of_forall hK)
  have h : T*b = a := by
    apply Subtype.ext
    ext x
    have h₀ : Tendsto (fun n => (S n*b).val x) atTop (𝓝 ((T*b).val x)) := hT (b.val x)
    have h₁ : Tendsto (fun n => (S n*b).val x) atTop (𝓝 (a.val x)) :=
      ((ContinuousLinearMap.apply ℂ M.V x).continuous.comp continuous_subtype_val).continuousAt.tendsto.comp ha
    exact tendsto_nhds_unique h₀ h₁
  exact h.symm ▸ haK

omit [PartialOrder B] [StarOrderedRing B] in
theorem strongLimit_commutator_mem_compact (S : ℕ → D) (T b : D)
    (hT : ∀ x, Tendsto (fun n => (S n).val x) atTop (𝓝 (T.val x)))
    (hK : ∀ n, (S n*b - b*S n).val ∈ M.compactOperators)
    (hNorm : CauchySeq fun n => S n*b - b*S n) : (T*b-b*T).val ∈ M.compactOperators := by
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hNorm
  have haK : a.val ∈ M.compactOperators :=
    M.isClosed_compactOperators.mem_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp ha)
      (Eventually.of_forall hK)
  have h : T*b-b*T = a := by
    apply Subtype.ext
    ext x
    have h₀ : Tendsto (fun n => (S n*b-b*S n).val x) atTop (𝓝 ((T*b-b*T).val x)) :=
      (hT (b.val x)).sub (b.val.continuous.continuousAt.tendsto.comp (hT x))
    have h₁ : Tendsto (fun n => (S n*b-b*S n).val x) atTop (𝓝 (a.val x)) :=
      ((ContinuousLinearMap.apply ℂ M.V x).continuous.comp continuous_subtype_val).continuousAt.tendsto.comp ha
    exact tendsto_nhds_unique h₀ h₁
  exact h.symm ▸ haK

end Bost.Analytic.HilbertModule
