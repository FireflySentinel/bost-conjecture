module

public import Bost.KK.Excision.Frame
public import Bost.KK.Excision.Sphere
public import Bost.KK.BottRadial

@[expose] public noncomputable section

open Filter Topology Set
open scoped Matrix.Norms.L2Operator unitInterval InnerProductSpace

namespace Bost.KK.Excision

open BottMatrix BottClifford Statement

def clampFirst (x : openCube 8) : ℝ := Set.projIcc (-1 : ℝ) 1 (by norm_num) (first x)

theorem continuous_clampFirst : Continuous clampFirst :=
  continuous_subtype_val.comp (continuous_projIcc.comp continuous_first)

theorem clampFirst_mem (x : openCube 8) : -1 ≤ clampFirst x ∧ clampFirst x ≤ 1 :=
  (Set.projIcc (-1 : ℝ) 1 (by norm_num) (first x)).property

def scale (x : openCube 8) : ℝ := (Real.sqrt (1 + radiusSq (tail x)))⁻¹

theorem continuous_scale : Continuous scale := by
  have h : Continuous fun x => radiusSq (tail x) :=
    continuous_finsetSum _ fun k _ => ((continuous_apply k).comp continuous_tail).pow 2
  exact (Real.continuous_sqrt.comp (continuous_const.add h)).inv₀ fun x =>
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (radiusSq_nonneg (tail x)))).ne'

theorem scale_nonneg (x : openCube 8) : 0 ≤ scale x := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem scale_sq (x : openCube 8) : scale x * scale x * (1 + radiusSq (tail x)) = 1 := by
  have h : 0 < 1 + radiusSq (tail x) := by have := radiusSq_nonneg (tail x); linarith
  rw [scale, ← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']

abbrev Eu₈ := EuclideanSpace ℝ (Fin 8)

theorem radiusSq_ofLp (v : Eu₈) : radiusSq v.ofLp = ‖v‖ ^ 2 := BottRadial.radius_eq_norm_sq v

def vectorB (x : openCube 8) : Eu₈ :=
  (BottRadial.denom (BottCube.homeo 8 x))⁻¹ • BottCube.homeo 8 x

def vectorA (x : openCube 8) : Eu₈ :=
  scale x • WithLp.toLp 2 (Function.update (point x) 0 (clampFirst x))

theorem continuous_vectorB : Continuous vectorB :=
  ((BottRadial.denom_continuous.comp (BottCube.homeo 8).continuous).inv₀ fun x =>
    (BottRadial.denom_pos (BottCube.homeo 8 x)).ne').smul (BottCube.homeo 8).continuous

theorem continuous_vectorA : Continuous vectorA :=
  continuous_scale.smul ((PiLp.continuous_toLp 2 fun _ : Fin 8 => ℝ).comp
    (continuous_point.update 0 continuous_clampFirst))

theorem norm_sq_vectorB (x : openCube 8) : ‖vectorB x‖ ^ 2 = 1 - BottRadial.cubeDefect x := by
  have h : 0 ≤ radiusSq (point x) := radiusSq_nonneg _
  have hn : ‖BottCube.homeo 8 x‖ ^ 2 = radiusSq (point x) := (radiusSq_ofLp _).symm
  rw [vectorB, norm_smul, mul_pow, Real.norm_of_nonneg
    (inv_nonneg.mpr (BottRadial.denom_pos _).le), inv_pow, BottRadial.denom,
    Real.sq_sqrt (by positivity), hn, cubeDefect_eq]
  field_simp
  ring

theorem norm_sq_vectorA (x : openCube 8) : ‖vectorA x‖ ^ 2 =
    (clampFirst x ^ 2 + radiusSq (tail x)) / (1 + radiusSq (tail x)) := by
  have hr : radiusSq (Function.update (point x) 0 (clampFirst x)) =
      clampFirst x ^ 2 + radiusSq (tail x) := by
    unfold radiusSq tail
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => Function.update (point x) 0 0 i ^ 2),
      Function.update_self, Function.update_self, zero_pow two_ne_zero, zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by
      rw [Function.update_of_ne (Fin.succ_ne_zero i),
        Function.update_of_ne (Fin.succ_ne_zero i)])
  have hs : scale x ^ 2 = (1 + radiusSq (tail x))⁻¹ := by
    rw [pow_two]
    exact eq_inv_of_mul_eq_one_left (scale_sq x)
  have hn : ‖WithLp.toLp 2 (Function.update (point x) 0 (clampFirst x))‖ ^ 2 =
      clampFirst x ^ 2 + radiusSq (tail x) := (radiusSq_ofLp _).symm.trans hr
  rw [vectorA, norm_smul, mul_pow, Real.norm_of_nonneg (scale_nonneg x), hs, hn,
    inv_mul_eq_div]

theorem cubeDefect_nonneg (x : openCube 8) : 0 ≤ BottRadial.cubeDefect x := by
  rw [cubeDefect_eq]
  exact inv_nonneg.mpr (by have := radiusSq_nonneg (point x); linarith)

theorem one_sub_vectorA (x : openCube 8) :
    0 ≤ 1 - ‖vectorA x‖ ^ 2 ∧ 1 - ‖vectorA x‖ ^ 2 ≤ 2 * BottRadial.cubeDefect x := by
  have hr := radiusSq_nonneg (tail x)
  have hu := clampFirst_mem x
  have hu2 : clampFirst x ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  have he : 1 - ‖vectorA x‖ ^ 2 = (1 - clampFirst x ^ 2) / (1 + radiusSq (tail x)) := by
    rw [norm_sq_vectorA]
    field_simp
    ring
  refine ⟨he ▸ div_nonneg (by linarith) (by linarith), ?_⟩
  rw [he]
  by_cases h : 1 ≤ |first x|
  · have h1 : clampFirst x ^ 2 = 1 := by
      rcases le_abs.mp h with h | h
      · have : clampFirst x = 1 := congrArg Subtype.val (Set.projIcc_of_right_le _ h)
        rw [this, one_pow]
      · have : clampFirst x = -1 :=
          congrArg Subtype.val (Set.projIcc_of_le_left _ (by linarith))
        rw [this, neg_one_sq]
    rw [h1, sub_self, zero_div]
    have := cubeDefect_nonneg x
    linarith
  have hf : first x ^ 2 ≤ 1 := by
    have h2 := abs_lt.mp (not_le.mp h)
    nlinarith [h2.1, h2.2]
  have hp := radiusSq_nonneg (point x)
  rw [cubeDefect_eq, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith),
    radius_split]
  nlinarith [sq_nonneg (clampFirst x), sq_nonneg (first x),
    mul_nonneg (sq_nonneg (clampFirst x)) (sq_nonneg (first x))]

theorem norm_vectorA_le (x : openCube 8) : ‖vectorA x‖ ≤ 1 := by
  have h := (one_sub_vectorA x).1
  nlinarith [norm_nonneg (vectorA x)]

theorem norm_vectorB_le (x : openCube 8) : ‖vectorB x‖ ≤ 1 := by
  have h := norm_sq_vectorB x
  have hd := cubeDefect_nonneg x
  nlinarith [norm_nonneg (vectorB x)]

theorem inner_vectorB_vectorA (x : openCube 8) : 0 ≤ ⟪vectorB x, vectorA x⟫_ℝ := by
  rw [vectorB, vectorA, real_inner_smul_left, real_inner_smul_right]
  refine mul_nonneg (inv_nonneg.mpr (BottRadial.denom_pos _).le)
    (mul_nonneg (scale_nonneg x) ?_)
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun k _ => ?_
  change 0 ≤ ⟪point x k, Function.update (point x) 0 (clampFirst x) k⟫_ℝ
  rw [RCLike.inner_apply, conj_trivial]
  by_cases hk : k = 0
  · rw [hk, Function.update_self]
    change 0 ≤ (Set.projIcc (-1 : ℝ) 1 (by norm_num) (first x) : ℝ) * first x
    rcases le_total (first x) (-1) with h | h
    · rw [Set.projIcc_of_le_left _ h]
      exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (by linarith)
    rcases le_total 1 (first x) with h' | h'
    · rw [Set.projIcc_of_right_le _ h']
      exact mul_nonneg zero_le_one (by linarith)
    rw [Set.projIcc_of_mem _ ⟨h, h'⟩]
    exact mul_self_nonneg _
  · rw [Function.update_of_ne hk]
    exact mul_self_nonneg _

def arcFrame (t : I) : Frame where
  w x := (arc (vectorB x) (vectorA x) t).ofLp
  continuous := by
    have hc : Continuous fun x => chord (vectorB x) (vectorA x) t := by
      unfold chord
      exact (continuous_vectorB.const_smul (1 - (t : ℝ))).add
        (continuous_vectorA.const_smul (t : ℝ))
    have hd : Continuous fun x => denom (vectorB x) (vectorA x) t :=
      (hc.norm.pow 2).add ((continuous_const.mul (continuous_const.sub
        (continuous_vectorB.norm.pow 2))).add (continuous_const.mul (continuous_const.sub
        (continuous_vectorA.norm.pow 2))))
    refine (PiLp.continuous_ofLp 2 fun _ : Fin 8 => ℝ).comp ?_
    exact (hd.sqrt.inv₀ fun x => (sqrt_denom_pos (norm_vectorB_le x) (norm_vectorA_le x)
      (inner_vectorB_vectorA x) t).ne').smul hc
  radius_le x := by
    rw [radiusSq_ofLp]
    exact pow_le_one₀ (norm_nonneg _) (arc_norm_le (norm_vectorB_le x) (norm_vectorA_le x)
      (inner_vectorB_vectorA x) t)
  boundary := by
    have h : Tendsto (fun x => 1 - radiusSq (arc (vectorB x) (vectorA x) t).ofLp)
        (cocompact (openCube 8)) (𝓝 0) := by
      have h6 : Tendsto (fun x => 6 * BottRadial.cubeDefect x) (cocompact (openCube 8)) (𝓝 0) := by
        simpa using tendsto_cubeDefect.const_mul 6
      refine squeeze_zero (fun x => ?_) (fun x => ?_) h6
      · rw [radiusSq_ofLp]
        have := pow_le_one₀ (n := 2) (norm_nonneg _) (arc_norm_le (norm_vectorB_le x)
          (norm_vectorA_le x) (inner_vectorB_vectorA x) t)
        linarith
      · rw [radiusSq_ofLp]
        refine (one_sub_arc_le (norm_vectorB_le x) (norm_vectorA_le x)
          (inner_vectorB_vectorA x) t).trans ?_
        have h1 := norm_sq_vectorB x
        have h2 := (one_sub_vectorA x).2
        linarith
    have h' := h.const_sub 1
    rw [sub_zero] at h'
    exact h'.congr fun x => by rw [sub_sub_cancel]

theorem cliffLinear_sub (a b : Fin 8 → ℝ) :
    cliffLinear ℂ (a - b) = cliffLinear ℂ a - cliffLinear ℂ b := by
  rw [eq_sub_iff_add_eq, ← cliffLinear_add, sub_add_cancel]

theorem dist_cliffLinear_arc (s t : I) (x : openCube 8) :
    ‖cliffLinear ℂ ((arcFrame s).w x) - cliffLinear ℂ ((arcFrame t).w x)‖ ≤
      20 * |(s : ℝ) - t| := by
  have h : ‖cliffLinear ℂ ((arcFrame s).w x - (arcFrame t).w x)‖ =
      ‖arc (vectorB x) (vectorA x) s - arc (vectorB x) (vectorA x) t‖ := by
    refine (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_cliffLinear_sq, ← pow_two]
    exact radiusSq_ofLp (arc (vectorB x) (vectorA x) s - arc (vectorB x) (vectorA x) t)
  rw [← cliffLinear_sub, h]
  exact arc_dist_le (norm_vectorB_le x) (norm_vectorA_le x) (inner_vectorB_vectorA x) s t

theorem arcFrame_zero (x : openCube 8) :
    cliffLinear ℂ ((arcFrame 0).w x) = BottRadial.cubeBounded ℂ x := by
  have h0 : (arcFrame 0).w x = (vectorB x).ofLp := by
    change (arc (vectorB x) (vectorA x) ((0 : I) : ℝ)).ofLp = (vectorB x).ofLp
    rw [Set.Icc.coe_zero, arc_zero]
  rw [h0, vectorB, BottRadial.cubeBounded, BottRadial.bounded]
  exact cliffLinear_smul _ _

theorem arcFrame_one (x : openCube 8) : (arcFrame 1).w x = (vectorA x).ofLp := by
  change (arc (vectorB x) (vectorA x) ((1 : I) : ℝ)).ofLp = (vectorA x).ofLp
  rw [Set.Icc.coe_one, arc_one]

end Bost.KK.Excision
