module

public import Bost.KK.RealCStar.Adjointable
public import Bost.Analytic.HilbertModuleStrongComposition

@[expose] public noncomputable section

namespace Bost.Analytic.HilbertModule

open Bost.KK.RealCStar Bost.Statement Filter ContinuousLinearMap
open scoped Topology

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] (M : HilbertModule 𝕜 B)

local notation "D" => M.adjointable
local instance dominatedRealAdjointableAlgebra : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance dominatedRealAdjointableStar : StarModule ℝ D where
  star_smul r T := by
    change star ((r:𝕜) • T)=(r:𝕜) • star T
    rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]


theorem norm_le_one_of_positive (S : D) (hS : IsPos S) (hS₁ : IsPos (1-S)) : ‖S‖≤1 :=
  (IsPos.norm_le (adjointable_isCStar M) hS hS₁).trans (show ‖(1 : D)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)

theorem norm_sq_apply_le_of_positive (S U : D) (hS : IsPos S) (hS₁ : IsPos (1-S)) (hSU : IsPos (U-S))
    (x : M.V) : ‖S.val x‖^2 ≤ ‖x‖*‖U.val x‖ := by
  have hSn := M.norm_le_one_of_positive S hS hS₁
  obtain ⟨Q,hQ⟩ := hS
  have hbound : ‖S.val x‖^2 ≤ ‖M.inner x (S.val x)‖ := by
    rw [hQ]
    change ‖(star Q).val (Q.val x)‖^2 ≤ _
    have h := (star Q).val.le_opNorm (Q.val x)
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,show ‖(star Q).val‖=‖star Q‖ from rfl,norm_star,pow_two ‖Q‖,← CStarRing.norm_star_mul_self] at h'
    have hh := (M.inner_norm (Q.val x)).symm.trans (congrArg norm (M.isAdjoint_star Q x (Q.val x)).symm.symm)
    calc _ ≤ ‖star Q*Q‖*‖Q.val x‖^2 := h'
      _ ≤ ‖Q.val x‖^2 := mul_le_of_le_one_left (sq_nonneg _) (hQ ▸ hSn)
      _ = ‖M.inner x ((star Q*Q).val x)‖ := hh
  have hSa : IsSelfAdjoint S := (show IsPos S from ⟨Q,hQ⟩).star_eq
  have hp : IsPos (M.inner x (S.val x)) := (adjointable_isPos_iff_inner M _ hSa).mp ⟨Q,hQ⟩ x
  have hdiff : IsPos (M.inner x (U.val x)-M.inner x (S.val x)) := by
    have h := (adjointable_isPos_iff_inner M _ hSU.star_eq).mp hSU x
    change IsPos (M.inner x (U.val x-S.val x)) at h
    rw [M.inner_sub_right] at h
    exact h
  exact hbound.trans ((IsPos.norm_le (Fact.out : IsCStar 𝕜 B) hp hdiff).trans (M.inner_bound _ _))

theorem positive_diff_le_one (S T : D) (hS : IsPos S) (hT : IsPos (1-T)) : IsPos (1-(T-S)) := by
  rw [show (1:D)-(T-S)=1-T+S by abel]
  exact IsPos.add (adjointable_isCStar M) hT hS

theorem cauchySeq_dominatedRealPositive (S U : ℕ → D) (hS : ∀ n, IsPos (S n) ∧ IsPos (1-S n))
    (hDom : ∀ n m, n ≤ m → IsPos (S m-S n) ∧ IsPos ((U m-U n)-(S m-S n)))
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
  have h₀ := M.positive_diff_le_one (S n) (S m) (hS n).1 (hS m).2
  have h := M.norm_sq_apply_le_of_positive (S m - S n) (U m - U n) (hDom n m hmn).1 h₀
    (hDom n m hmn).2 x
  have h' : dist ((S m).val x) ((S n).val x) ^ 2 ≤ ‖x‖ * dist ((U m).val x) ((U n).val x) := by
    rw [dist_eq_norm,dist_eq_norm]
    exact h
  have hb : (‖x‖ + 1) * dist ((U m).val x) ((U n).val x) < ε ^ 2 := calc
    _ < (‖x‖ + 1) * δ := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
    _ = _ := by unfold δ; field_simp
  have hl := h'.trans_lt ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans_lt hb)
  nlinarith [dist_nonneg (x := (S m).val x) (y := (S n).val x)]

theorem exists_strongLimit_of_dominatedRealPositive (S U : ℕ → D) (hS : ∀ n, IsPos (S n) ∧ IsPos (1-S n))
    (hDom : ∀ n m, n ≤ m → IsPos (S m-S n) ∧ IsPos ((U m-U n)-(S m-S n)))
    (hU : ∀ x, CauchySeq fun n => (U n).val x) :
    ∃ T : D, star T = T ∧ ‖T‖ ≤ 1 ∧ ∀ x, Tendsto (fun n => (S n).val x) atTop (𝓝 (T.val x)) := by
  choose T hT using fun x => cauchySeq_tendsto_of_complete (M.cauchySeq_dominatedRealPositive S U hS hDom hU x)
  have hBound (n : ℕ) : ‖S n‖ ≤ 1 :=
    M.norm_le_one_of_positive (S n) (hS n).1 (hS n).2
  have hnorm (x : M.V) : ‖T x‖ ≤ 1 * ‖x‖ := le_of_tendsto (hT x).norm
    (Eventually.of_forall fun n => ((S n).val.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hBound n) (norm_nonneg _)))
  let L := ({ toFun := T
              map_add' := fun x y => tendsto_nhds_unique (hT (x+y))
                (by simpa only [map_add] using (hT x).add (hT y))
              map_smul' := fun r x => tendsto_nhds_unique (hT (r • x))
                (by simpa only [map_smul, RingHom.id_apply] using tendsto_const_nhds.smul (hT x)) } : M.V →ₗ[𝕜] M.V).mkContinuous
    1 hnorm
  have hAdj : M.IsAdjoint L L := by
    intro x y
    have h₁ := (M.continuous_inner_left y).continuousAt.tendsto.comp (hT x)
    have h₂ := (M.innerCLM x).continuous.continuousAt.tendsto.comp (hT y)
    exact tendsto_nhds_unique h₁ (h₂.congr (fun n => by
      have h := M.isAdjoint_star (S n) x y
      rw [(hS n).1.star_eq] at h
      exact h.symm))
  let F : D := ⟨L,L,hAdj⟩
  exact ⟨F, Subtype.ext ((M.isAdjoint_star F).unique hAdj),
    ContinuousLinearMap.opNorm_le_bound L zero_le_one hnorm, hT⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

theorem norm_comp_le_sqrt_of_positive (S U : D) (hS : IsPos S) (hS₁ : IsPos (1-S)) (hSU : IsPos (U-S))
    (L : V →L[𝕜] M.V) :
    ‖S.val.comp L‖ ≤ Real.sqrt (‖L‖ * ‖U.val.comp L‖) := by
  let K := ‖L‖ * ‖U.val.comp L‖
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have h := M.norm_sq_apply_le_of_positive S U hS hS₁ hSU (L x)
  have h' : ‖L x‖ * ‖U.val (L x)‖ ≤ K*‖x‖^2 := calc
    _ ≤ (‖L‖*‖x‖)*(‖U.val.comp L‖*‖x‖) :=
      mul_le_mul (L.le_opNorm x) ((U.val.comp L).le_opNorm x) (norm_nonneg _) (by positivity)
    _ = _ := by unfold K; ring
  have hSq : K*‖x‖^2 = (Real.sqrt K*‖x‖)^2 := by rw [mul_pow,Real.sq_sqrt hK]
  exact le_of_sq_le_sq ((h.trans h').trans_eq hSq) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

theorem cauchySeq_comp_of_dominatedRealPositive (S U : ℕ → D) (hS : ∀ n, IsPos (S n) ∧ IsPos (1-S n))
    (hDom : ∀ n m, n ≤ m → IsPos (S m-S n) ∧ IsPos ((U m-U n)-(S m-S n))) (L : V →L[𝕜] M.V)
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
  have hOne := M.positive_diff_le_one (S n) (S m) (hS n).1 (hS m).2
  have hNorm := M.norm_comp_le_sqrt_of_positive (S m-S n) (U m-U n) (hDom n m hmn).1 hOne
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

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem tendsto_comp_of_realStrongLimit (S : ℕ → D) (T : D) (L : V →L[𝕜] M.V)
    (hT : ∀ x, Tendsto (fun n => (S n).val x) atTop (𝓝 (T.val x)))
    (hNorm : CauchySeq fun n => (S n).val.comp L) :
    Tendsto (fun n => (S n).val.comp L) atTop (𝓝 (T.val.comp L)) := by
  obtain ⟨R,hR⟩ := cauchySeq_tendsto_of_complete hNorm
  suffices h : T.val.comp L = R by rw [h]; exact hR
  apply ContinuousLinearMap.ext
  intro x
  exact tendsto_nhds_unique (hT (L x))
    ((ContinuousLinearMap.apply 𝕜 M.V x).continuous.continuousAt.tendsto.comp hR)

end Bost.Analytic.HilbertModule
