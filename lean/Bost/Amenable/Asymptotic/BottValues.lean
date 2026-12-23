module

public import Bost.Amenable.Asymptotic.CubeElement
public import Bost.Amenable.Asymptotic.BottFunctions
public import Bost.Amenable.Asymptotic.RhoProjection
public import Bost.Amenable.Asymptotic.RhoPath
public import Bost.Analytic.C0CoefficientTensor

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty unitInterval ComplexConjugate

namespace Bost.Asymptotic

open Statement Analytic

def bottHomotopyValue (i j : Fin 2) (s r x : ℝ) : ℂ :=
  !![(((1 + (2 * bottBlendDiagonal s r x - 1) / bottRadius s r x) / 2 : ℝ) : ℂ),
      bottBlendCorner s r x / (bottRadius s r x : ℂ);
    conj (bottBlendCorner s r x) / (bottRadius s r x : ℂ),
      -(((1 + (2 * bottBlendDiagonal s r x - 1) / bottRadius s r x) / 2 : ℝ) : ℂ)] i j

theorem bottHomotopyValue_boundary (i j : Fin 2) (s : ℝ) {r x : ℝ}
    (h : (r = 0 ∨ r = 1) ∨ (x = 0 ∨ x = 1)) : bottHomotopyValue i j s r x = 0 := by
  have hK : bottBlendDiagonal s r x = 0 := by
    rw [bottBlendDiagonal, (stereo_boundary h).1, (rotationDiagonal_boundary h).1, mul_zero,
      mul_zero, add_zero]
  have hM : bottBlendCorner s r x = 0 := by
    rw [bottBlendCorner, (stereo_boundary h).2, (rotationDiagonal_boundary h).2, mul_zero,
      mul_zero, add_zero]
  have hN : bottRadius s r x = 1 := by
    rw [bottRadius, hK, hM, map_zero]
    norm_num
  unfold bottHomotopyValue
  rw [hK, hM, hN]
  fin_cases i <;> fin_cases j <;> norm_num

theorem continuous_bottHomotopyValue (i j : Fin 2) :
    Continuous fun z : I × (I × I) => bottHomotopyValue i j z.1 z.2.1 z.2.2 := by
  have hs : Continuous fun z : I × (I × I) => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h1 : Continuous fun z : I × (I × I) => stereoDiagonal z.2.1 z.2.2 :=
    continuous_stereoDiagonal.comp continuous_snd
  have h2 : Continuous fun z : I × (I × I) => stereoCorner z.2.1 z.2.2 :=
    continuous_stereoCorner.comp continuous_snd
  have hr : Continuous fun z : I × (I × I) => (z.2.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hx : Continuous fun z : I × (I × I) => (z.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hw : Continuous fun z : I × (I × I) => circlePoint z.2.2 := continuous_circlePoint.comp hx
  have ha : Continuous fun z : I × (I × I) => cubeAlpha z.2.1 := continuous_cubeAlpha.comp hr
  have h3 : Continuous fun z : I × (I × I) => rotationDiagonal z.2.1 z.2.2 :=
    ha.mul (Complex.continuous_normSq.comp hw)
  have h4 : Continuous fun z : I × (I × I) => rotationCorner z.2.1 z.2.2 :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ha)).mul
      (((Complex.continuous_ofReal.comp hr).neg.mul hw).add
        ((continuous_const.sub (Complex.continuous_ofReal.comp hr)).mul
          (Complex.continuous_conj.comp hw)))
  have hK : Continuous fun z : I × (I × I) => bottBlendDiagonal z.1 z.2.1 z.2.2 :=
    ((continuous_const.sub hs).mul h1).add (hs.mul h3)
  have hM : Continuous fun z : I × (I × I) => bottBlendCorner z.1 z.2.1 z.2.2 :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub hs)).mul h2).add
      ((Complex.continuous_ofReal.comp hs).mul h4)
  have hN : Continuous fun z : I × (I × I) => bottRadius z.1 z.2.1 z.2.2 :=
    Real.continuous_sqrt.comp ((((continuous_const.mul hK).sub continuous_const).pow 2).add
      (continuous_const.mul (Complex.continuous_normSq.comp hM)))
  have hN0 (z : I × (I × I)) : bottRadius z.1 z.2.1 z.2.2 ≠ 0 :=
    (bottRadius_pos z.1.property.1 z.1.property.2 z.2.1.property.1 z.2.1.property.2
      z.2.2.property.1 z.2.2.property.2).ne'
  have hNc (z : I × (I × I)) : ((bottRadius z.1 z.2.1 z.2.2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hN0 z)
  have hd : Continuous fun z : I × (I × I) =>
      (((1 + (2 * bottBlendDiagonal z.1 z.2.1 z.2.2 - 1) / bottRadius z.1 z.2.1 z.2.2) / 2 :
        ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_const.add
      (((continuous_const.mul hK).sub continuous_const).div hN hN0)).div_const 2)
  unfold bottHomotopyValue
  fin_cases i <;> fin_cases j
  · exact hd
  · exact hM.div (Complex.continuous_ofReal.comp hN) hNc
  · exact (Complex.continuous_conj.comp hM).div (Complex.continuous_ofReal.comp hN) hNc
  · exact hd.neg

theorem bottHomotopyValue_star (i j : Fin 2) (s r x : ℝ) :
    conj (bottHomotopyValue i j s r x) = bottHomotopyValue j i s r x := by
  unfold bottHomotopyValue
  fin_cases i <;> fin_cases j <;> simp [map_div₀, map_ofNat]

theorem bottHomotopyValue_idempotent (i j : Fin 2) {s r x : ℝ} (hN : bottRadius s r x ≠ 0) :
    bottHomotopyValue i 0 s r x * bottHomotopyValue 0 j s r x +
      bottHomotopyValue i 1 s r x * bottHomotopyValue 1 j s r x +
      (if i = 1 then bottHomotopyValue i j s r x else 0) +
      (if j = 1 then bottHomotopyValue i j s r x else 0) = bottHomotopyValue i j s r x := by
  have hsq : bottRadius s r x ^ 2 = (2 * bottBlendDiagonal s r x - 1) ^ 2 +
      4 * Complex.normSq (bottBlendCorner s r x) :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)))
  set k : ℝ := (1 + (2 * bottBlendDiagonal s r x - 1) / bottRadius s r x) / 2 with hk
  set m : ℂ := bottBlendCorner s r x / (bottRadius s r x : ℂ) with hm
  have hm' : conj (bottBlendCorner s r x) / (bottRadius s r x : ℂ) = conj m := by
    rw [hm, map_div₀, Complex.conj_ofReal]
  have hn : Complex.normSq m = Complex.normSq (bottBlendCorner s r x) / bottRadius s r x ^ 2 := by
    rw [hm, map_div₀, Complex.normSq_ofReal, pow_two]
  have h : k ^ 2 + Complex.normSq m = k := by
    rw [hn, hk]
    field_simp
    linear_combination (-1 : ℝ) * hsq
  have h' : (k : ℂ) ^ 2 + m * conj m = k := by
    rw [Complex.mul_conj]
    exact_mod_cast h
  unfold bottHomotopyValue
  rw [← hk, ← hm, hm']
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination h'
  · ring
  · ring
  · linear_combination h'

end Bost.Asymptotic
