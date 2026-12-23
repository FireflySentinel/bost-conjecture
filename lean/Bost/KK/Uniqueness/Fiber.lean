module

public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.KK.Uniqueness

open Bost.Analytic

section Fiber

variable {𝕜 : Type} [RCLike 𝕜] {B C : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C]
  {M : HilbertModule 𝕜 B} {N : HilbertModule 𝕜 C} (ev : M.V →L[𝕜] N.V) (q : B → C)
  (hq : ∀ x y, N.inner (ev x) (ev y) = q (M.inner x y)) (hqn : ∀ b, ‖q b‖ ≤ ‖b‖)

include hq in
theorem norm_ev_sq (x : M.V) : ‖ev x‖ ^ 2 = ‖q (M.inner x x)‖ := by
  rw [← N.inner_norm, hq]

include hq hqn in
theorem norm_ev_le (x : M.V) : ‖ev x‖ ≤ ‖x‖ := by
  have h : ‖ev x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_ev_sq ev q hq, ← M.inner_norm]
    exact hqn _
  exact le_of_sq_le_sq h (norm_nonneg _)

include hq in
theorem norm_ev_selfAdjoint_sq {R : M.V →L[𝕜] M.V} (hR : M.IsAdjoint R R) (z : M.V) :
    ‖ev (R z)‖ ^ 2 ≤ ‖ev z‖ * ‖ev (R (R z))‖ := by
  rw [norm_ev_sq ev q hq, hR z (R z), ← hq]
  exact N.inner_bound _ _

include hq in
theorem norm_ev_pow_le (n : ℕ) : ∀ {R : M.V →L[𝕜] M.V}, M.IsAdjoint R R → ∀ z : M.V,
    ‖ev (R z)‖ ^ (2 ^ n) ≤ ‖ev z‖ ^ (2 ^ n - 1) * ‖ev ((R ^ (2 ^ n)) z)‖ := by
  induction n with
  | zero =>
    intro R _ z
    simp
  | succ n ih =>
    intro R hR z
    have hRR : M.IsAdjoint (R * R) (R * R) := hR.mul hR
    have h1 := ih hRR z
    have h2 := norm_ev_selfAdjoint_sq ev q hq hR z
    have hpow : (R * R) ^ (2 ^ n) = R ^ (2 ^ (n + 1)) := by
      rw [← sq, ← pow_mul, ← pow_succ']
    calc ‖ev (R z)‖ ^ (2 ^ (n + 1)) = (‖ev (R z)‖ ^ 2) ^ (2 ^ n) := by
          rw [← pow_mul, ← pow_succ']
      _ ≤ (‖ev z‖ * ‖ev (R (R z))‖) ^ (2 ^ n) := pow_le_pow_left₀ (by positivity) h2 _
      _ = ‖ev z‖ ^ (2 ^ n) * ‖ev ((R * R) z)‖ ^ (2 ^ n) := mul_pow _ _ _
      _ ≤ ‖ev z‖ ^ (2 ^ n) * (‖ev z‖ ^ (2 ^ n - 1) * ‖ev (((R * R) ^ (2 ^ n)) z)‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖ev z‖ ^ (2 ^ (n + 1) - 1) * ‖ev ((R ^ (2 ^ (n + 1))) z)‖ := by
          rw [hpow, ← mul_assoc, ← pow_add]
          congr 2
          rw [pow_succ]
          omega

include hq hqn in
theorem norm_ev_selfAdjoint_le {R : M.V →L[𝕜] M.V} (hR : M.IsAdjoint R R) (z : M.V) :
    ‖ev (R z)‖ ≤ ‖R‖ * ‖ev z‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have ha : 0 ≤ ‖ev (R z)‖ := norm_nonneg _
  have hb : 0 ≤ ‖ev z‖ := norm_nonneg _
  have hbound (n : ℕ) : ‖ev (R z)‖ ^ (2 ^ n) ≤
      ‖ev z‖ ^ (2 ^ n - 1) * (‖R‖ ^ (2 ^ n) * ‖z‖) := by
    refine (norm_ev_pow_le ev q hq n hR z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (norm_ev_le ev q hq hqn _).trans (((R ^ (2 ^ n)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le' R (pow_pos two_pos n)) (norm_nonneg _)))
  rcases hb.eq_or_lt with hb0 | hbpos
  · have h2 := norm_ev_selfAdjoint_sq ev q hq hR z
    rw [← hb0, zero_mul] at h2
    rw [← hb0, mul_zero] at hlt
    nlinarith [sq_nonneg ‖ev (R z)‖]
  rcases (norm_nonneg R).eq_or_lt with hR0 | hRpos
  · have hR' : R = 0 := norm_eq_zero.mp hR0.symm
    simp [hR'] at hlt
  set K := ‖R‖ * ‖ev z‖ with hK
  have hKpos : 0 < K := mul_pos hRpos hbpos
  set r := ‖ev (R z)‖ / K with hr
  have hr1 : 1 < r := by rw [hr, one_lt_div hKpos]; exact hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖z‖ / ‖ev z‖) hr1
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hle : r ^ n ≤ r ^ (2 ^ n) := pow_le_pow_right₀ hr1.le (Nat.lt_two_pow_self (n := n)).le
  have hbN : ‖ev z‖ ^ (2 ^ n) = ‖ev z‖ ^ (2 ^ n - 1) * ‖ev z‖ := by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  have hkey : r ^ (2 ^ n) ≤ ‖z‖ / ‖ev z‖ := by
    rw [hr, div_pow, div_le_div_iff₀ (pow_pos hKpos _) hbpos, hK, mul_pow, hbN]
    calc ‖ev (R z)‖ ^ (2 ^ n) * ‖ev z‖ ≤
        (‖ev z‖ ^ (2 ^ n - 1) * (‖R‖ ^ (2 ^ n) * ‖z‖)) * ‖ev z‖ :=
          mul_le_mul_of_nonneg_right (hbound n) hb
      _ = ‖z‖ * (‖R‖ ^ (2 ^ n) * (‖ev z‖ ^ (2 ^ n - 1) * ‖ev z‖)) := by ring
  linarith

include hq hqn in
theorem norm_ev_apply_le {S S' : M.V →L[𝕜] M.V} (h : M.IsAdjoint S S') (x : M.V) :
    ‖ev (S x)‖ ≤ Real.sqrt ‖S' * S‖ * ‖ev x‖ := by
  have hR : M.IsAdjoint (S' * S) (S' * S) := h.symm.mul h
  have h1 : ‖ev (S x)‖ ^ 2 ≤ ‖ev x‖ * ‖ev ((S' * S) x)‖ := by
    rw [norm_ev_sq ev q hq, h x (S x), ← hq]
    exact N.inner_bound _ _
  have h2 := norm_ev_selfAdjoint_le ev q hq hqn hR x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  calc ‖ev (S x)‖ ^ 2 ≤ ‖ev x‖ * ‖ev ((S' * S) x)‖ := h1
    _ ≤ ‖ev x‖ * (‖S' * S‖ * ‖ev x‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖S' * S‖ * ‖ev x‖ ^ 2 := by ring

def fiberOp (S : M.V →L[𝕜] M.V) : N.V →L[𝕜] N.V :=
  LinearMap.extendOfNorm (ev.comp S).toLinearMap ev.toLinearMap

variable {ev} (hd : DenseRange ev)

include hq hqn hd in
theorem fiberOp_apply {S S' : M.V →L[𝕜] M.V} (h : M.IsAdjoint S S') (x : M.V) :
    fiberOp ev S (ev x) = ev (S x) :=
  LinearMap.extendOfNorm_eq hd ⟨_, norm_ev_apply_le ev q hq hqn h⟩ x

include hd in
theorem eq_of_comp_ev {L L' : N.V →L[𝕜] N.V} (h : ∀ x, L (ev x) = L' (ev x)) : L = L' :=
  ContinuousLinearMap.ext fun y => hd.induction_on y (isClosed_eq L.continuous L'.continuous) h

include hq hqn hd in
theorem fiberOp_eq {S S' : M.V →L[𝕜] M.V} (h : M.IsAdjoint S S') {L : N.V →L[𝕜] N.V}
    (hL : ∀ x, L (ev x) = ev (S x)) : fiberOp ev S = L :=
  eq_of_comp_ev hd fun x => by rw [fiberOp_apply q hq hqn hd h, hL]

include hq hqn hd in
theorem fiberOp_isAdjoint [StarModule 𝕜 C] {S S' : M.V →L[𝕜] M.V} (h : M.IsAdjoint S S') :
    N.IsAdjoint (fiberOp ev S) (fiberOp ev S') := by
  intro y y'
  refine hd.induction_on₂ (p := fun y y' => N.inner (fiberOp ev S y) y' =
    N.inner y (fiberOp ev S' y')) (isClosed_eq
      (N.continuous_pairing.comp (((fiberOp ev S).continuous.comp continuous_fst).prodMk
        continuous_snd))
      (N.continuous_pairing.comp (continuous_fst.prodMk
        ((fiberOp ev S').continuous.comp continuous_snd)))) (fun x x' => ?_) y y'
  rw [fiberOp_apply q hq hqn hd h, fiberOp_apply q hq hqn hd h.symm, hq, hq, h x x']

include hq hqn hd in
theorem fiberOp_mul {S S' R R' : M.V →L[𝕜] M.V} (hS : M.IsAdjoint S S') (hR : M.IsAdjoint R R') :
    fiberOp ev (S * R) = fiberOp ev S * fiberOp ev R :=
  fiberOp_eq q hq hqn hd (hS.mul hR) fun x => by
    change fiberOp ev S (fiberOp ev R (ev x)) = ev (S (R x))
    rw [fiberOp_apply q hq hqn hd hR, fiberOp_apply q hq hqn hd hS]

include hq hqn hd in
theorem fiberOp_add {S S' R R' : M.V →L[𝕜] M.V} (hS : M.IsAdjoint S S') (hR : M.IsAdjoint R R') :
    fiberOp ev (S + R) = fiberOp ev S + fiberOp ev R :=
  fiberOp_eq q hq hqn hd (hS.add hR) fun x => by
    change fiberOp ev S (ev x) + fiberOp ev R (ev x) = ev (S x + R x)
    rw [map_add, fiberOp_apply q hq hqn hd hS, fiberOp_apply q hq hqn hd hR]

include hq hqn hd in
theorem fiberOp_one : fiberOp ev (1 : M.V →L[𝕜] M.V) = 1 :=
  fiberOp_eq q hq hqn hd (S' := 1) (fun _ _ => rfl) fun _ => rfl

include hq hqn hd in
theorem norm_fiberOp_le [StarModule 𝕜 B] (T : M.adjointable) : ‖fiberOp ev T.val‖ ≤ ‖T‖ := by
  have hT := M.isAdjoint_star T
  have hn : Real.sqrt ‖(star T).val * T.val‖ = ‖T‖ := by
    have h := CStarRing.norm_star_mul_self (x := T)
    change Real.sqrt ‖star T * T‖ = ‖T‖
    rw [h, Real.sqrt_mul_self (norm_nonneg _)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  refine hd.induction_on y (isClosed_le (continuous_norm.comp (fiberOp ev T.val).continuous)
    (continuous_const.mul continuous_norm)) fun x => ?_
  rw [fiberOp_apply q hq hqn hd hT, ← hn]
  exact norm_ev_apply_le ev q hq hqn hT x

end Fiber

end Bost.KK.Uniqueness
