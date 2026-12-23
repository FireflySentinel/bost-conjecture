module

public import Bost.Analytic.HilbertModuleDominatedLimit

@[expose] public section

noncomputable section
open Filter
open scoped Topology CStarAlgebra

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M : HilbertModule ℂ B) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "D" => M.adjointable
local instance strongCompositionOrder : PartialOrder D := CStarAlgebra.spectralOrder D
local instance strongCompositionStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D

theorem norm_comp_le_sqrt_of_nonneg_le (S U : D) (hS : 0 ≤ S) (hS₁ : S ≤ 1) (hSU : S ≤ U)
    (L : V →L[ℂ] M.V) :
    ‖S.val.comp L‖ ≤ Real.sqrt (‖L‖ * ‖U.val.comp L‖) := by
  let K := ‖L‖ * ‖U.val.comp L‖
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have h := M.norm_sq_apply_le_of_nonneg_le S U hS hS₁ hSU (L x)
  have h' : ‖L x‖ * ‖U.val (L x)‖ ≤ K*‖x‖^2 := calc
    _ ≤ (‖L‖*‖x‖)*(‖U.val.comp L‖*‖x‖) :=
      mul_le_mul (L.le_opNorm x) ((U.val.comp L).le_opNorm x) (norm_nonneg _) (by positivity)
    _ = _ := by unfold K; ring
  have hSq : K*‖x‖^2 = (Real.sqrt K*‖x‖)^2 := by rw [mul_pow,Real.sq_sqrt hK]
  exact le_of_sq_le_sq ((h.trans h').trans_eq hSq) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

theorem cauchySeq_comp_of_dominatedPositive (S U : ℕ → D) (hS : ∀ n, 0 ≤ S n ∧ S n ≤ 1)
    (hDom : ∀ n m, n ≤ m → 0 ≤ S m-S n ∧ S m-S n ≤ U m-U n) (L : V →L[ℂ] M.V)
    (hU : CauchySeq fun n => (U n).val.comp L) : CauchySeq fun n => (S n).val.comp L := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let δ := ε^2 / (‖L‖+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hU δ hδ
  refine ⟨N,fun m hm n hn => ?_⟩
  wlog hmn : n ≤ m generalizing m n
  · rw [dist_comm]
    exact this n hn m hm (le_of_not_ge hmn)
  have hOne : S m-S n ≤ 1 := (sub_le_self _ (hS n).1).trans (hS m).2
  have hNorm := M.norm_comp_le_sqrt_of_nonneg_le (S m-S n) (U m-U n) (hDom n m hmn).1 hOne
    (hDom n m hmn).2 L
  let c := dist ((U m).val.comp L) ((U n).val.comp L)
  have hC : ‖(U m-U n).val.comp L‖ = c := by
    unfold c
    rw [dist_eq_norm]; rfl
  have hSmall : ‖L‖*c < ε^2 := calc
    _ ≤ (‖L‖+1)*c := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < (‖L‖+1)*δ := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
    _ = _ := by unfold δ; field_simp
  have hRoot : Real.sqrt (‖L‖*c) < ε := by
    by_contra! hbad
    have hSq := pow_le_pow_left₀ hε.le hbad 2
    rw [Real.sq_sqrt (mul_nonneg (norm_nonneg _) dist_nonneg)] at hSq
    exact (not_le_of_gt hSmall) hSq
  have hDist : dist ((S m).val.comp L) ((S n).val.comp L) ≤ Real.sqrt (‖L‖*c) := by
    rw [dist_eq_norm,← hC]
    exact hNorm
  exact hDist.trans_lt hRoot

omit [PartialOrder B] [StarOrderedRing B] in
theorem tendsto_comp_of_strongLimit (S : ℕ → D) (T : D) (L : V →L[ℂ] M.V)
    (hT : ∀ x, Tendsto (fun n => (S n).val x) atTop (𝓝 (T.val x)))
    (hNorm : CauchySeq fun n => (S n).val.comp L) :
    Tendsto (fun n => (S n).val.comp L) atTop (𝓝 (T.val.comp L)) := by
  obtain ⟨R,hR⟩ := cauchySeq_tendsto_of_complete hNorm
  suffices h : T.val.comp L = R by rw [h]; exact hR
  apply ContinuousLinearMap.ext
  intro x
  exact tendsto_nhds_unique (hT (L x))
    ((ContinuousLinearMap.apply ℂ M.V x).continuous.continuousAt.tendsto.comp hR)

end Bost.Analytic.HilbertModule
