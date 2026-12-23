module

public import Bost.Amenable.Asymptotic.Morphism
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Bost.Amenable.Asymptotic.RhoParameter

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

open Analytic Statement

def circleGenerator : C₀(openCube 1, ℂ) where
  toFun x := Complex.exp (2 * Real.pi * Complex.I * (x.val 0 : ℝ)) - 1
  continuous_toFun := by
    have h : Continuous fun x : openCube 1 => (x.val 0 : ℝ) :=
      continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val)
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp h))).sub continuous_const
  zero_at_infty' := by
    let f : (Fin 1 → I) → ℂ := fun y =>
      Complex.exp (2 * Real.pi * Complex.I * (y 0 : ℝ)) - 1
    have hf : Continuous f := by
      change Continuous fun y : Fin 1 → I =>
        Complex.exp (2 * Real.pi * Complex.I * (y 0 : ℝ)) - 1
      fun_prop
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hK : IsCompact {y : Fin 1 → I | ε ≤ ‖f y‖} :=
      (isClosed_le continuous_const hf.norm).isCompact
    have hsub : {y : Fin 1 → I | ε ≤ ‖f y‖} ⊆ openCube 1 := by
      intro y hy
      change ¬ ∃ i, y i = 0 ∨ y i = 1
      rintro ⟨i, hi⟩
      rw [Subsingleton.elim i 0] at hi
      have h0 : f y = 0 := by
        rcases hi with h | h
        · change Complex.exp (2 * Real.pi * Complex.I * ((y 0 : I) : ℝ)) - 1 = 0
          rw [h, Icc.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
        · change Complex.exp (2 * Real.pi * Complex.I * ((y 0 : I) : ℝ)) - 1 = 0
          rw [h, Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, sub_self]
      change ε ≤ ‖f y‖ at hy
      rw [h0, norm_zero] at hy
      exact not_lt.mpr hy hε
    have hc : IsCompact ((Subtype.val : openCube 1 → (Fin 1 → I)) ⁻¹' {y | ε ≤ ‖f y‖}) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hK
        (by rwa [Subtype.range_coe])
    filter_upwards [hc.compl_mem_cocompact] with x hx
    rw [dist_zero_right]
    exact not_le.mp hx

theorem circleGenerator_apply (x : openCube 1) :
    circleGenerator x = Complex.exp (2 * Real.pi * Complex.I * (x.val 0 : ℝ)) - 1 := rfl

theorem circleGenerator_unitary :
    star circleGenerator + circleGenerator + star circleGenerator * circleGenerator = 0 := by
  refine ZeroAtInftyContinuousMap.ext fun x => ?_
  change star (circleGenerator x) + circleGenerator x +
    star (circleGenerator x) * circleGenerator x = 0
  have h : star (Complex.exp (2 * Real.pi * Complex.I * (x.val 0 : ℝ))) *
      Complex.exp (2 * Real.pi * Complex.I * (x.val 0 : ℝ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    refine (congrArg Complex.exp ?_).trans Complex.exp_zero
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [circleGenerator_apply, star_sub, star_one, sub_mul, mul_sub, mul_sub, h, one_mul, mul_one,
    one_mul]
  ring

theorem circleGenerator_normal :
    circleGenerator * star circleGenerator = star circleGenerator * circleGenerator :=
  mul_comm _ _

variable {G J : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra J]
  {α : IsometricAction ℂ G C₀(openCube 1, ℂ)} {β : IsometricAction ℂ G J}

def rhoPath (φ : AsymptoticMorphism α β) (x : openCube 1) : J :=
  min 1 (rhoParameter x) • φ.map (rhoTime x) circleGenerator

theorem continuous_rhoPath (φ : AsymptoticMorphism α β) : Continuous (rhoPath φ) :=
  (continuous_const.min continuous_rhoParameter).smul
    ((φ.continuous_time circleGenerator).comp continuous_rhoTime)

theorem exists_norm_rhoPath_le (φ : AsymptoticMorphism α β) : ∃ M : ℝ, ∀ x, ‖rhoPath φ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := φ.bounded circleGenerator
  refine ⟨M, fun x => ?_⟩
  rw [rhoPath, norm_smul, Real.norm_of_nonneg (le_min zero_le_one (rhoParameter_pos x).le)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans (hM _)

theorem tendsto_rhoPath_unitary (φ : AsymptoticMorphism α β) :
    Tendsto (fun x => star (rhoPath φ x) + rhoPath φ x + star (rhoPath φ x) * rhoPath φ x)
      (cocompact (openCube 1)) (𝓝 0) ∧
    Tendsto (fun x => star (rhoPath φ x) + rhoPath φ x + rhoPath φ x * star (rhoPath φ x))
      (cocompact (openCube 1)) (𝓝 0) := by
  have hb (x : openCube 1) (p : J) (hp : ‖p‖ ≤ ‖φ.map (rhoTime x) circleGenerator‖ ^ 2) :
      ‖star (rhoPath φ x) + rhoPath φ x + (min 1 (rhoParameter x)) ^ 2 • p‖ ≤
        min 1 (rhoParameter x) * (4 * (‖φ.map (rhoTime x) circleGenerator‖ +
          ‖φ.map (rhoTime x) circleGenerator‖ ^ 2)) := by
    have hm0 : 0 ≤ min 1 (rhoParameter x) := le_min zero_le_one (rhoParameter_pos x).le
    have hm1 : min 1 (rhoParameter x) ≤ 1 := min_le_left _ _
    have hn : ‖rhoPath φ x‖ = min 1 (rhoParameter x) * ‖φ.map (rhoTime x) circleGenerator‖ := by
      rw [rhoPath, norm_smul, Real.norm_of_nonneg hm0]
    refine (norm_add₃_le).trans ?_
    rw [norm_star, hn, norm_smul, Real.norm_of_nonneg (pow_nonneg hm0 2)]
    have h2 : (min 1 (rhoParameter x)) ^ 2 * ‖p‖ ≤
        min 1 (rhoParameter x) * ‖φ.map (rhoTime x) circleGenerator‖ ^ 2 :=
      mul_le_mul (by nlinarith) hp (norm_nonneg _) hm0
    nlinarith [norm_nonneg (φ.map (rhoTime x) circleGenerator), mul_nonneg hm0
      (norm_nonneg (φ.map (rhoTime x) circleGenerator)), mul_nonneg hm0
      (pow_nonneg (norm_nonneg (φ.map (rhoTime x) circleGenerator)) 2)]
  have hlin : Tendsto (fun t => star (φ.map t circleGenerator) + φ.map t circleGenerator +
      φ.map t (star circleGenerator * circleGenerator)) atTop (𝓝 0) := by
    have h1 := φ.asymptotic_star circleGenerator
    have h2 := φ.asymptotic_add (star circleGenerator + circleGenerator)
      (star circleGenerator * circleGenerator)
    have h3 := φ.asymptotic_add (star circleGenerator) circleGenerator
    have h0 := φ.asymptotic_smul 0 0
    simp only [zero_smul, sub_zero] at h0
    rw [circleGenerator_unitary] at h2
    have h := ((h0.sub h2).sub h3).sub h1
    simp only [sub_zero] at h
    refine h.congr fun t => ?_
    abel
  have hmul (e : Set.Ici (1 : ℝ) → J)
      (he : Tendsto (fun t => φ.map t (star circleGenerator * circleGenerator) - e t) atTop (𝓝 0)) :
      Tendsto (fun t => star (φ.map t circleGenerator) + φ.map t circleGenerator + e t)
        atTop (𝓝 0) := by
    have h := hlin.sub he
    rw [sub_zero] at h
    refine h.congr fun t => ?_
    abel
  have hs1 : Tendsto (fun t => φ.map t (star circleGenerator * circleGenerator) -
      star (φ.map t circleGenerator) * φ.map t circleGenerator) atTop (𝓝 0) := by
    have h1 := φ.asymptotic_mul (star circleGenerator) circleGenerator
    have h2 : Tendsto (fun t => (φ.map t (star circleGenerator) -
        star (φ.map t circleGenerator)) * φ.map t circleGenerator) atTop (𝓝 0) := by
      obtain ⟨M, hM⟩ := φ.bounded circleGenerator
      have h := (φ.asymptotic_star circleGenerator).norm.mul_const M
      rw [norm_zero, zero_mul] at h
      exact squeeze_zero_norm (fun t => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _))) h
    have h := h1.add h2
    rw [add_zero] at h
    refine h.congr fun t => ?_
    rw [sub_mul]
    abel
  have hs2 : Tendsto (fun t => φ.map t (star circleGenerator * circleGenerator) -
      φ.map t circleGenerator * star (φ.map t circleGenerator)) atTop (𝓝 0) := by
    have h1 := φ.asymptotic_mul circleGenerator (star circleGenerator)
    rw [circleGenerator_normal] at h1
    have h2 : Tendsto (fun t => φ.map t circleGenerator * (φ.map t (star circleGenerator) -
        star (φ.map t circleGenerator))) atTop (𝓝 0) := by
      obtain ⟨M, hM⟩ := φ.bounded circleGenerator
      have h := (φ.asymptotic_star circleGenerator).norm.const_mul M
      rw [norm_zero, mul_zero] at h
      exact squeeze_zero_norm (fun t => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))) h
    have h := h1.add h2
    rw [add_zero] at h
    refine h.congr fun t => ?_
    rw [mul_sub]
    abel
  have hsmul (x : openCube 1) (p : J) (hu : 1 ≤ rhoParameter x) :
      star (rhoPath φ x) + rhoPath φ x + (min 1 (rhoParameter x)) ^ 2 • p =
        star (φ.map (rhoTime x) circleGenerator) + φ.map (rhoTime x) circleGenerator + p := by
    rw [rhoPath, min_eq_left hu, one_smul, one_pow, one_smul]
  have hsq (x : openCube 1) (p q : J) :
      (min 1 (rhoParameter x) • p) * (min 1 (rhoParameter x) • q) =
        (min 1 (rhoParameter x)) ^ 2 • (p * q) := by
    rw [smul_mul_smul_comm, pow_two]
  have hst (x : openCube 1) : star (rhoPath φ x) =
      min 1 (rhoParameter x) • star (φ.map (rhoTime x) circleGenerator) := by
    rw [rhoPath, star_smul, star_trivial (min 1 (rhoParameter x))]
  obtain ⟨M, hM⟩ := φ.bounded circleGenerator
  have hC (x : openCube 1) : min 1 (rhoParameter x) *
      (4 * (‖φ.map (rhoTime x) circleGenerator‖ + ‖φ.map (rhoTime x) circleGenerator‖ ^ 2)) ≤
      min 1 (rhoParameter x) * (4 * (M + M ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (le_min zero_le_one (rhoParameter_pos x).le)
    have h := hM (rhoTime x)
    nlinarith [norm_nonneg (φ.map (rhoTime x) circleGenerator)]
  refine ⟨tendsto_rhoDefect _ (4 * (M + M ^ 2)) (fun x => ?_) _ (hmul _ hs1) (fun x hu => ?_),
    tendsto_rhoDefect _ (4 * (M + M ^ 2)) (fun x => ?_) _ (hmul _ hs2) (fun x hu => ?_)⟩
  · have h : star (rhoPath φ x) * rhoPath φ x = (min 1 (rhoParameter x)) ^ 2 •
        (star (φ.map (rhoTime x) circleGenerator) * φ.map (rhoTime x) circleGenerator) := by
      rw [hst, rhoPath, hsq]
    rw [h]
    exact (hb x _ ((norm_mul_le _ _).trans_eq (by rw [norm_star, pow_two]))).trans (hC x)
  · have h : star (rhoPath φ x) * rhoPath φ x = (min 1 (rhoParameter x)) ^ 2 •
        (star (φ.map (rhoTime x) circleGenerator) * φ.map (rhoTime x) circleGenerator) := by
      rw [hst, rhoPath, hsq]
    rw [h]
    exact hsmul x _ hu
  · have h : rhoPath φ x * star (rhoPath φ x) = (min 1 (rhoParameter x)) ^ 2 •
        (φ.map (rhoTime x) circleGenerator * star (φ.map (rhoTime x) circleGenerator)) := by
      rw [hst, rhoPath, hsq]
    rw [h]
    exact (hb x _ ((norm_mul_le _ _).trans_eq (by rw [norm_star, pow_two]))).trans (hC x)
  · have h : rhoPath φ x * star (rhoPath φ x) = (min 1 (rhoParameter x)) ^ 2 •
        (φ.map (rhoTime x) circleGenerator * star (φ.map (rhoTime x) circleGenerator)) := by
      rw [hst, rhoPath, hsq]
    rw [h]
    exact hsmul x _ hu

end Bost.Asymptotic
