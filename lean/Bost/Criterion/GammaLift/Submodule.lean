module

public import Bost.Analytic.HilbertModuleComplete
public import Bost.Analytic.HilbertModuleCompact
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

@[expose] public noncomputable section

open Set Filter Topology

namespace Bost.Criterion.GammaLift

open Analytic

universe u v w

theorem exists_sandwich {𝒜 : Type*} [CStarAlgebra 𝒜] {T : 𝒜} (hT : IsSelfAdjoint T) {e : ℝ}
    (he : 0 < e) : ∃ S : 𝒜, ‖T - T * (T * S) * T‖ < e := by
  obtain ⟨d, hd, hde⟩ : ∃ d : ℝ, 0 < d ∧ Real.sqrt d < e := by
    refine ⟨(e / 2) ^ 2, by positivity, ?_⟩
    rw [Real.sqrt_sq (by positivity)]
    exact half_lt_self he
  let f : ℝ → ℝ := fun t => (t * t + d)⁻¹
  have hden (t : ℝ) : 0 < t * t + d := add_pos_of_nonneg_of_pos (mul_self_nonneg t) hd
  have hf : Continuous f :=
    ((continuous_id.mul continuous_id).add continuous_const).inv₀ fun t => (hden t).ne'
  refine ⟨cfc f T, lt_of_le_of_lt ?_ hde⟩
  have h2 : cfc (fun t : ℝ => t * (t * f t) * t) T = T * (T * cfc f T) * T := by
    rw [cfc_mul (fun t : ℝ => t * (t * f t)) (fun t => t) T
      (continuous_id.mul (continuous_id.mul hf)).continuousOn continuousOn_id,
      cfc_mul (fun t : ℝ => t) (fun t => t * f t) T continuousOn_id
        (continuous_id.mul hf).continuousOn,
      cfc_mul (fun t : ℝ => t) f T continuousOn_id hf.continuousOn, cfc_id' ℝ T]
  have h1 : T - T * (T * cfc f T) * T = cfc (fun t : ℝ => t - t * (t * f t) * t) T := by
    rw [cfc_sub (fun t : ℝ => t) (fun t => t * (t * f t) * t) T continuousOn_id
      ((continuous_id.mul (continuous_id.mul hf)).mul continuous_id).continuousOn,
      cfc_id' ℝ T, h2]
  rw [h1]
  refine norm_cfc_le (Real.sqrt_nonneg _) fun t _ => ?_
  have h4 : t - t * (t * f t) * t = t * d / (t * t + d) := by
    change t - t * (t * (t * t + d)⁻¹) * t = t * d / (t * t + d)
    have h5 := (hden t).ne'
    field_simp
    ring
  have h6 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd.le
  have h7 : |t| * d ≤ Real.sqrt d * (t * t + d) := by
    have h8 := mul_nonneg (Real.sqrt_nonneg d) (mul_self_nonneg (|t| - Real.sqrt d))
    have h9 := mul_nonneg (abs_nonneg t) hd.le
    have h10 := abs_mul_abs_self t
    nlinarith [mul_nonneg (abs_nonneg t) (mul_nonneg (Real.sqrt_nonneg d) (Real.sqrt_nonneg d)),
      mul_nonneg (Real.sqrt_nonneg d) (mul_self_nonneg t)]
  rw [h4, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hd, abs_of_pos (hden t),
    div_le_iff₀ (hden t)]
  exact h7

variable {D : Type u} [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace ℂ D]
  [StarModule ℂ D] [CompleteSpace D] (M : HilbertModule.{_, _, w} ℂ D)
  (C : Type v) [NonUnitalCStarAlgebra C]

structure CoeffSubmodule where
  coeff : C →⋆ₙₐ[ℂ] D
  norm_coeff (c : C) : ‖coeff c‖ = ‖c‖
  vectors : Submodule ℂ M.V
  closed : IsClosed (vectors : Set M.V)
  right_mem (c : C) (x : M.V) : x ∈ vectors → M.right (coeff c) x ∈ vectors
  inner_mem (x y : M.V) : x ∈ vectors → y ∈ vectors → ∃ c, coeff c = M.inner x y
  positive (x : M.V) : x ∈ vectors → ∃ s : C, M.inner x x = coeff (star s * s)

namespace CoeffSubmodule

variable {M C} (N : CoeffSubmodule M C)

omit [StarModule ℂ D] [CompleteSpace D] in
theorem coeff_injective : Function.Injective N.coeff := fun a b h => by
  refine sub_eq_zero.mp (norm_eq_zero.mp ?_)
  rw [← N.norm_coeff, map_sub, h, sub_self, norm_zero]

def pair (x y : N.vectors) : C := (N.inner_mem x y x.2 y.2).choose

omit [StarModule ℂ D] [CompleteSpace D] in
theorem coeff_pair (x y : N.vectors) : N.coeff (N.pair x y) = M.inner x.1 y.1 :=
  (N.inner_mem x y x.2 y.2).choose_spec

omit [StarModule ℂ D] [CompleteSpace D] in
theorem norm_pair_le (x y : N.vectors) : ‖N.pair x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [← N.norm_coeff, N.coeff_pair]
  exact M.inner_bound x.1 y.1

def rightLinear : C →ₗ[ℂ] N.vectors →ₗ[ℂ] N.vectors :=
  LinearMap.mk₂ ℂ (fun c x => ⟨M.right (N.coeff c) x.1, N.right_mem c x.1 x.2⟩)
    (fun a b x => Subtype.ext (by
      change M.right (N.coeff (a + b)) x.1 = M.right (N.coeff a) x.1 + M.right (N.coeff b) x.1
      rw [map_add, map_add, add_apply]))
    (fun r a x => Subtype.ext (by
      change M.right (N.coeff (r • a)) x.1 = r • M.right (N.coeff a) x.1
      rw [map_smul, map_smul, _root_.smul_apply]))
    (fun c x y => Subtype.ext (map_add (M.right (N.coeff c)) x.1 y.1))
    (fun r c x => Subtype.ext (map_smul (M.right (N.coeff c)) r x.1))

def rightCLM : C →L[ℂ] N.vectors →L[ℂ] N.vectors :=
  N.rightLinear.mkContinuous₂ 1 fun c x => by
    rw [one_mul, ← N.norm_coeff]
    exact M.right_bound (N.coeff c) x.1

omit [StarModule ℂ D] [CompleteSpace D] in
theorem rightCLM_val (c : C) (x : N.vectors) : (N.rightCLM c x).1 = M.right (N.coeff c) x.1 := rfl

def module : HilbertModule.{_, _, w} ℂ C where
  V := N.vectors
  complete := N.closed.completeSpace_coe
  right := N.rightCLM
  right_mul a b x := Subtype.ext (by
    rw [rightCLM_val, rightCLM_val, rightCLM_val, map_mul, M.right_mul])
  right_bound c x := by
    change ‖M.right (N.coeff c) x.1‖ ≤ ‖c‖ * ‖x.1‖
    rw [← N.norm_coeff]
    exact M.right_bound _ _
  inner := N.pair
  inner_add x y z := N.coeff_injective (by
    rw [map_add, N.coeff_pair, N.coeff_pair, N.coeff_pair]
    exact M.inner_add x.1 y.1 z.1)
  inner_smul r x y := N.coeff_injective (by
    rw [map_smul, N.coeff_pair, N.coeff_pair]
    exact M.inner_smul r x.1 y.1)
  inner_right x y c := N.coeff_injective (by
    rw [map_mul, N.coeff_pair, N.coeff_pair]
    exact M.inner_right x.1 y.1 (N.coeff c))
  inner_star x y := N.coeff_injective (by
    rw [map_star, N.coeff_pair, N.coeff_pair]
    exact M.inner_star x.1 y.1)
  inner_positive x := by
    obtain ⟨s, hs⟩ := N.positive x.1 x.2
    exact ⟨s, N.coeff_injective ((N.coeff_pair x x).trans hs)⟩
  inner_norm x := by
    rw [← N.norm_coeff, N.coeff_pair]
    exact M.inner_norm x.1
  inner_bound := N.norm_pair_le

def restrictCLM (T : M.V →L[ℂ] M.V) (hT : ∀ x ∈ N.vectors, T x ∈ N.vectors) :
    N.module.V →L[ℂ] N.module.V :=
  (T.comp N.vectors.subtypeL).codRestrict N.vectors fun x => hT x.1 x.2

omit [StarModule ℂ D] [CompleteSpace D] in
theorem restrictCLM_val (T : M.V →L[ℂ] M.V) (hT : ∀ x ∈ N.vectors, T x ∈ N.vectors)
    (x : N.module.V) : (N.restrictCLM T hT x).1 = T x.1 := rfl

omit [StarModule ℂ D] [CompleteSpace D] in
theorem isAdjoint_restrictCLM {T S : M.V →L[ℂ] M.V} (h : M.IsAdjoint T S)
    (hT : ∀ x ∈ N.vectors, T x ∈ N.vectors) (hS : ∀ x ∈ N.vectors, S x ∈ N.vectors) :
    N.module.IsAdjoint (N.restrictCLM T hT) (N.restrictCLM S hS) := fun x y =>
  N.coeff_injective ((N.coeff_pair ⟨T x.1, hT x.1 x.2⟩ y).trans
    ((h x.1 y.1).trans (N.coeff_pair x ⟨S y.1, hS y.1 y.2⟩).symm))

omit [CompleteSpace D] in
theorem restrictCLM_mem_compact_of_sandwich (T : M.adjointable) (hT : star T = T)
    (hr : ∀ x, T.val x ∈ N.vectors) (R : M.V →L[ℂ] M.V) (hR : R ∈ M.compactOperators) :
    N.restrictCLM (T.val * R * T.val) (fun _ _ => hr _) ∈ N.module.compactOperators := by
  have hA : M.IsAdjoint T.val T.val := by
    have h := M.isAdjoint_star T
    rwa [hT] at h
  let Φ : (M.V →L[ℂ] M.V) →L[ℂ] (N.module.V →L[ℂ] N.module.V) :=
    LinearMap.mkContinuous
      { toFun := fun R => N.restrictCLM (T.val * R * T.val) (fun _ _ => hr _)
        map_add' := fun a b => ContinuousLinearMap.ext fun x => Subtype.ext (by
          change T.val ((a + b) (T.val x.1)) = T.val (a (T.val x.1)) + T.val (b (T.val x.1))
          rw [add_apply, map_add])
        map_smul' := fun r a => ContinuousLinearMap.ext fun x => Subtype.ext (by
          change T.val ((r • a) (T.val x.1)) = r • T.val (a (T.val x.1))
          rw [_root_.smul_apply, map_smul]) }
      (‖T.val‖ * ‖T.val‖) fun a => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
        change ‖T.val (a (T.val x.1))‖ ≤ ‖T.val‖ * ‖T.val‖ * ‖a‖ * ‖x.1‖
        refine (T.val.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ((a.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (T.val.le_opNorm _) (norm_nonneg _)))
          (norm_nonneg _)).trans_eq (by ring))
  have hgen : Submodule.span ℂ (range fun p : M.V × M.V => M.rankOne p.1 p.2) ≤
      N.module.compactOperators.comap Φ.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    have h : Φ (M.rankOne x y) =
        N.module.rankOne ⟨T.val x, hr x⟩ ⟨T.val y, hr y⟩ := by
      refine ContinuousLinearMap.ext fun z => Subtype.ext ?_
      refine Eq.trans ?_
        (congrArg (fun a => M.right a (T.val x)) (N.coeff_pair ⟨T.val y, hr y⟩ z)).symm
      change T.val (M.right (M.inner y (T.val z.1)) x) = M.right (M.inner (T.val y) z.1) (T.val x)
      rw [hA.rightLinear x _, hA y z.1]
    change Φ (M.rankOne x y) ∈ N.module.compactOperators
    rw [h]
    exact N.module.rankOne_mem_compact _ _
  have hclosed : IsClosed (Φ ⁻¹' (N.module.compactOperators : Set _)) :=
    N.module.isClosed_compactOperators.preimage Φ.continuous
  exact closure_minimal hgen hclosed hR

omit [CompleteSpace D] in
theorem restrictCLM_mem_compact (T : M.adjointable) (hT : star T = T)
    (hr : ∀ x, T.val x ∈ N.vectors) (hK : T.val ∈ M.compactOperators) :
    N.restrictCLM T.val (fun _ _ => hr _) ∈ N.module.compactOperators := by
  refine N.module.isClosed_compactOperators.closure_eq.le
    (Metric.mem_closure_iff.mpr fun e he => ?_)
  obtain ⟨S, h3⟩ := exists_sandwich (𝒜 := M.adjointable) (T := T) hT he
  let R : M.adjointable := T * S
  have hR : R.val ∈ M.compactOperators := M.mul_adjointable_mem_compact S hK
  refine ⟨N.restrictCLM (T.val * R.val * T.val) (fun _ _ => hr _),
    N.restrictCLM_mem_compact_of_sandwich T hT hr R.val hR, ?_⟩
  have h6 : ‖N.restrictCLM T.val (fun _ _ => hr _) -
      N.restrictCLM (T.val * R.val * T.val) (fun _ _ => hr _)‖ ≤ ‖T - T * R * T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    change ‖(T - T * R * T).val x.1‖ ≤ ‖T - T * R * T‖ * ‖x.1‖
    exact (T - T * R * T).val.le_opNorm x.1
  rw [dist_eq_norm]
  exact lt_of_le_of_lt h6 h3

end CoeffSubmodule

end Bost.Criterion.GammaLift
