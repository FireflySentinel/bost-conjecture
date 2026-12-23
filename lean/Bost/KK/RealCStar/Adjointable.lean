module

public import Bost.KK.RealCStar.Basic
public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Tactic.Module

@[expose] public noncomputable section
open ContinuousLinearMap

namespace Bost.KK.RealCStar

open Analytic Statement

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] (M : HilbertModule 𝕜 B)

local notation "D" => M.adjointable
local instance : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance : StarModule ℝ D where
  star_smul r T := by
    change star ((r : 𝕜) • T) = (r : 𝕜) • star T
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal]


omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem inner_mul_star_self (S : D) (x : M.V) :
    M.inner x ((star S * S).val x) = M.inner (S.val x) (S.val x) :=
  (M.isAdjoint_star S x (S.val x)).symm

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [StarModule 𝕜 B] in
theorem inner_real_smul (a : ℝ) (x y : M.V) :
    M.inner x ((a : 𝕜) • y) = (a : 𝕜) • M.inner x y := M.inner_smul _ _ _

theorem adjointable_norm_sub_star_mul (S : D) (c : ℝ) (hc : 0 < c) (hS : ‖S‖^2 ≤ c) :
    ‖algebraMap ℝ D c - star S * S‖ ≤ c := by
  let R : D := algebraMap ℝ D c - star S * S
  let H : D := algebraMap ℝ D (2*c) - S * star S
  have hH : IsSelfAdjoint H := (IsSelfAdjoint.algebraMap D (IsSelfAdjoint.all _)).sub
    (IsSelfAdjoint.mul_star_self S)
  have hnH : ‖algebraMap ℝ D (2*c) - H‖ ≤ 2*c := by
    change ‖algebraMap ℝ D (2*c) - (algebraMap ℝ D (2*c) - S * star S)‖ ≤ 2*c
    rw [sub_sub_cancel, CStarRing.norm_self_mul_star, ← pow_two]
    linarith
  obtain ⟨Q,hQ,hQQ,-, -⟩ := exists_sqrt_of_norm_sub_le hH (by positivity : 0 < 2*c) hnH
  have hRs : star R = R := ((IsSelfAdjoint.algebraMap D (IsSelfAdjoint.all c)).sub
    (IsSelfAdjoint.star_mul_self S)).star_eq
  have hAlg : R * R + star (Q*S)*(Q*S) = algebraMap ℝ D (c^2) := by
    rw [star_mul, hQ.star_eq, ← mul_assoc, mul_assoc (star S), hQQ]
    dsimp [R,H]
    simp only [Algebra.algebraMap_eq_smul_one, pow_two, smul_mul_assoc, mul_smul_comm, 
      one_mul, mul_one, mul_sub, sub_mul, two_mul]
    noncomm_ring
    module
  have hBound (x : M.V) : ‖R.val x‖ ≤ c * ‖x‖ := by
    have hInner : ( (c^2 : ℝ) : 𝕜) • M.inner x x - M.inner (R.val x) (R.val x) =
        M.inner ((Q*S).val x) ((Q*S).val x) := by
      have h := congrArg (fun U : D => M.inner x (U.val x)) hAlg
      change M.inner x ((R*R).val x + (star (Q*S)*(Q*S)).val x) =
        M.inner x (((c^2 : ℝ) : 𝕜) • x) at h
      rw [M.inner_add, inner_mul_star_self M, M.inner_smul] at h
      have hRR := M.isAdjoint_star R x (R.val x)
      rw [hRs] at hRR
      change M.inner (R.val x) (R.val x) = M.inner x ((R*R).val x) at hRR
      rw [← hRR] at h
      exact (eq_sub_of_add_eq' h).symm
    have hp : IsPos (M.inner (R.val x) (R.val x)) := M.inner_positive _
    have horder : IsPos ((((c^2 : ℝ) : 𝕜) • M.inner x x) - M.inner (R.val x) (R.val x)) :=
      hInner ▸ M.inner_positive _
    have hh := IsPos.norm_le (Fact.out : IsCStar 𝕜 B) hp horder
    rw [M.inner_norm, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg c), M.inner_norm] at hh
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow]
  exact ContinuousLinearMap.opNorm_le_bound R.val hc.le hBound

theorem adjointable_isUnit_add_star_mul (S : D) (c : ℝ) (hc : 0 < c) :
    IsUnit (algebraMap ℝ D c + star S * S) := by
  let k := ‖S‖^2 + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hR : ‖algebraMap ℝ D k - star S * S‖ ≤ k :=
    adjointable_norm_sub_star_mul M S k hk (by dsimp [k]; linarith)
  let X : D := (c+k)⁻¹ • (algebraMap ℝ D k - star S * S)
  have hX : ‖X‖ < 1 := by
    change ‖(((c+k)⁻¹ : ℝ) : 𝕜) • (algebraMap ℝ D k - star S * S).val‖ < 1
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (add_nonneg hc.le hk.le))]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr (add_nonneg hc.le hk.le)))
    rw [inv_mul_lt_iff₀ (add_pos hc hk)]
    linarith
  have hU : IsUnit (1-X) := isUnit_one_sub_of_norm_lt_one hX
  have hEq : algebraMap ℝ D (c+k) * (1-X) = algebraMap ℝ D c + star S*S := by
    dsimp [X]
    rw [mul_sub, mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
      mul_inv_cancel₀ (add_pos hc hk).ne', one_smul]
    rw [← Algebra.algebraMap_eq_smul_one, map_add]
    abel
  rw [← hEq]
  exact (IsUnit.map (algebraMap ℝ D) (isUnit_iff_ne_zero.mpr (add_pos hc hk).ne')).mul hU

theorem adjointable_specReal [Nontrivial D] : SpecReal D := by
  apply specReal_of Set.univ
  · intro T hT
    exact ⟨0, T, Set.mem_univ _, hT, by simp⟩
  · intro g _ s c
    exact Set.mem_univ _
  · intro g _ hg c hc
    simpa only [hg.star_eq] using adjointable_isUnit_add_star_mul M g c hc

theorem adjointable_isCStar : IsCStar 𝕜 D := by
  apply isCStar_iff_quasi.2
  intro S
  have hU : IsUnit (1 + star S * S) := by
    simpa only [map_one] using adjointable_isUnit_add_star_mul M S 1 zero_lt_one
  let U : D := ↑hU.unit⁻¹
  have hl : (1 + star S * S) * U = 1 := hU.mul_val_inv
  have hr : U * (1 + star S * S) = 1 := hU.val_inv_mul
  refine ⟨U-1, ?_, ?_⟩
  · rw [mul_sub, mul_one]
    rw [add_mul, one_mul] at hl
    rw [show U - 1 + star S * S + (star S * S * U - star S*S) = U + star S*S*U - 1 by abel, hl, sub_self]
  · rw [sub_mul, one_mul]
    rw [mul_add, mul_one] at hr
    rw [show star S*S + (U-1) + (U*(star S*S) - star S*S) = U + U*(star S*S) - 1 by abel,
      hr, sub_self]

theorem adjointable_isPos_iff_inner (T : D) (hT : IsSelfAdjoint T) :
    IsPos T ↔ ∀ x : M.V, IsPos (M.inner x (T.val x)) := by
  constructor
  · rintro ⟨S,rfl⟩ x
    rw [inner_mul_star_self M]
    exact M.inner_positive _
  · intro h
    let k := ‖T‖+1
    have hk : 0 < k := by dsimp [k]; positivity
    let H : D := algebraMap ℝ D (2*k) - T
    have hsH : IsSelfAdjoint H := (IsSelfAdjoint.algebraMap D (IsSelfAdjoint.all _)).sub hT
    have hnH : ‖algebraMap ℝ D (2*k) - H‖ ≤ 2*k := by
      change ‖algebraMap ℝ D (2*k) - (algebraMap ℝ D (2*k) - T)‖ ≤ 2*k
      rw [sub_sub_cancel]
      dsimp [k]
      linarith [norm_nonneg T.val]
    obtain ⟨Q,hQ,hQQ,-,hcomm⟩ := exists_sqrt_of_norm_sub_le hsH (by positivity : 0<2*k) hnH
    have hTQ : Commute T Q := hcomm T ((Algebra.commute_algebraMap_left (2*k) T).symm.sub_right (Commute.refl T))
    let R := algebraMap ℝ D k - T
    have hRsa := (IsSelfAdjoint.algebraMap D (IsSelfAdjoint.all k)).sub hT
    have hAlg : R*R + Q*T*Q = algebraMap ℝ D (k^2) := by
      rw [hTQ.symm.eq, mul_assoc T Q Q, hQQ]
      dsimp only [R,H]
      simp only [Algebra.algebraMap_eq_smul_one, pow_two, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one, mul_sub, sub_mul]
      noncomm_ring
      module
    have hnR : ‖R‖ ≤ k := by
      apply ContinuousLinearMap.opNorm_le_bound R.val hk.le
      intro x
      have hInner : ((k^2 : ℝ) : 𝕜) • M.inner x x - M.inner (R.val x) (R.val x) =
          M.inner (Q.val x) (T.val (Q.val x)) := by
        have h₀ := congrArg (fun U : D => M.inner x (U.val x)) hAlg
        change M.inner x ((R*R).val x + Q.val (T.val (Q.val x))) =
          M.inner x (((k^2 : ℝ) : 𝕜) • x) at h₀
        rw [M.inner_add, M.inner_smul] at h₀
        have hRR := M.isAdjoint_star R x (R.val x)
        rw [hRsa.star_eq] at hRR
        have hQQ' := M.isAdjoint_star Q x (T.val (Q.val x))
        rw [hQ.star_eq] at hQQ'
        change M.inner (R.val x) (R.val x) = M.inner x ((R*R).val x) at hRR
        rw [← hRR, ← hQQ'] at h₀
        exact (eq_sub_of_add_eq' h₀).symm
      have hpos : IsPos (M.inner (R.val x) (R.val x)) := M.inner_positive _
      have horder : IsPos ((((k^2 : ℝ) : 𝕜) • M.inner x x) - M.inner (R.val x) (R.val x)) :=
        hInner ▸ h (Q.val x)
      have hh := IsPos.norm_le (Fact.out : IsCStar 𝕜 B) hpos horder
      rw [M.inner_norm, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg k), M.inner_norm] at hh
      apply le_of_sq_le_sq _ (by positivity)
      rwa [mul_pow]
    obtain ⟨S,hS,hSS,-,-⟩ := exists_sqrt_of_norm_sub_le hT hk hnR
    exact ⟨S, by rw [hS.star_eq, hSS]⟩

end Bost.KK.RealCStar
