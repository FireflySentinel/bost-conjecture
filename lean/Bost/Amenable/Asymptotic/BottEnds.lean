module

public import Bost.Amenable.Asymptotic.BottPath

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty unitInterval ComplexConjugate

namespace Bost.Asymptotic

open Statement Analytic

theorem bottRadius_zero (r x : ℝ) : bottRadius 0 r x = 1 := by
  have h := stereo_projection r x
  have e : (2 * bottBlendDiagonal 0 r x - 1) ^ 2 +
      4 * Complex.normSq (bottBlendCorner 0 r x) = 1 := by
    have h1 : bottBlendDiagonal 0 r x = stereoDiagonal r x := by
      rw [bottBlendDiagonal, sub_zero, one_mul, zero_mul, add_zero]
    have h2 : bottBlendCorner 0 r x = stereoCorner r x := by
      rw [bottBlendCorner, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
        add_zero]
    rw [h1, h2]
    linear_combination 4 * h
  rw [bottRadius, e, Real.sqrt_one]

theorem bottRadius_one {r x : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : bottRadius 1 r x = 1 := by
  have h := rotation_projection r x h0 h1
  have e : (2 * bottBlendDiagonal 1 r x - 1) ^ 2 +
      4 * Complex.normSq (bottBlendCorner 1 r x) = 1 := by
    have h1 : bottBlendDiagonal 1 r x = rotationDiagonal r x := by
      rw [bottBlendDiagonal, sub_self, zero_mul, one_mul, zero_add]
    have h2 : bottBlendCorner 1 r x = rotationCorner r x := by
      rw [bottBlendCorner, sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul,
        zero_add]
    rw [h1, h2]
    linear_combination 4 * h
  rw [bottRadius, e, Real.sqrt_one]

theorem bottHomotopy_zero : bottHomotopy 0 = bottEntry := by
  funext i j
  refine ZeroAtInftyContinuousMap.ext fun y => ZeroAtInftyContinuousMap.ext fun x => ?_
  have hy := openCube_one_coord y
  have hx := openCube_one_coord x
  rw [bottHomotopy_apply, bottEntry_apply]
  set r : ℝ := (y.val 0 : ℝ) with hr
  set t : ℝ := (x.val 0 : ℝ) with ht
  have ha : cubeAlpha r ≠ 0 := (mul_pos hy.1 (sub_pos.mpr hy.2)).ne'
  have hb : cubeAlpha t ≠ 0 := (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  have hA : bottCoordinate y = (2 * r - 1) / cubeAlpha r := rfl
  have hB : bottCoordinate x = (2 * t - 1) / cubeAlpha t := rfl
  have hD : stereoDenominator r t ≠ 0 := fun e => ha (stereoDenominator_eq_zero e).1
  have hs : 1 + bottCoordinate y ^ 2 + bottCoordinate x ^ 2 =
      stereoDenominator r t / (cubeAlpha r ^ 2 * cubeAlpha t ^ 2) := by
    rw [hA, hB, stereoDenominator]
    field_simp
  have hk : stereoDiagonal r t = 1 / (1 + bottCoordinate y ^ 2 + bottCoordinate x ^ 2) := by
    rw [hs, one_div_div, stereoDiagonal]
  have hm : stereoCorner r t =
      ((bottCoordinate y : ℂ) + (bottCoordinate x : ℂ) * Complex.I) /
        ((1 + bottCoordinate y ^ 2 + bottCoordinate x ^ 2 : ℝ) : ℂ) := by
    have haC : (cubeAlpha r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have hbC : (cubeAlpha t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    have hDC : (stereoDenominator r t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
    rw [hs, hA, hB, stereoCorner]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    field_simp
  have h1 : bottBlendDiagonal 0 r t = stereoDiagonal r t := by
    rw [bottBlendDiagonal, sub_zero, one_mul, zero_mul, add_zero]
  have h2 : bottBlendCorner 0 r t = stereoCorner r t := by
    rw [bottBlendCorner, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
      add_zero]
  have h3 : (1 + (2 * stereoDiagonal r t - 1) / 1) / 2 = stereoDiagonal r t := by ring
  change bottHomotopyValue i j 0 r t = _
  unfold bottHomotopyValue bottEntryValue
  rw [bottRadius_zero, h1, h2, h3, hk, hm, Complex.ofReal_one, div_one, div_one, map_div₀,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  fin_cases i <;> fin_cases j <;> simp [neg_div, sub_eq_add_neg]

def bottWeightDiagonal : C₀(openCube 1, ℂ) :=
  cubeElem ⟨fun r : I => (cubeAlpha r : ℂ),
      Complex.continuous_ofReal.comp (continuous_cubeAlpha.comp continuous_subtype_val)⟩
    (by simp [cubeAlpha]) (by simp [cubeAlpha])

def bottWeightLeft : C₀(openCube 1, ℂ) :=
  cubeElem ⟨fun r : I => (Real.sqrt (cubeAlpha r) * (r : ℝ) : ℝ),
      Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp
        (continuous_cubeAlpha.comp continuous_subtype_val)).mul continuous_subtype_val)⟩
    (by simp [cubeAlpha]) (by simp [cubeAlpha])

def bottWeightRight : C₀(openCube 1, ℂ) :=
  cubeElem ⟨fun r : I => (Real.sqrt (cubeAlpha r) * (1 - (r : ℝ)) : ℝ),
      Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp
        (continuous_cubeAlpha.comp continuous_subtype_val)).mul
          (continuous_const.sub continuous_subtype_val))⟩
    (by simp [cubeAlpha]) (by simp [cubeAlpha])

theorem bottHomotopy_one (i j : Fin 2) : bottHomotopy 1 i j =
    !![scalarCoefficientSection bottWeightDiagonal (star circleGenerator * circleGenerator),
      -scalarCoefficientSection bottWeightLeft circleGenerator +
        scalarCoefficientSection bottWeightRight (star circleGenerator);
      -scalarCoefficientSection bottWeightLeft (star circleGenerator) +
        scalarCoefficientSection bottWeightRight circleGenerator,
      -scalarCoefficientSection bottWeightDiagonal
        (star circleGenerator * circleGenerator)] i j := by
  refine ZeroAtInftyContinuousMap.ext fun y => ZeroAtInftyContinuousMap.ext fun x => ?_
  have h0 := (y.val 0).property.1
  have h1 := (y.val 0).property.2
  rw [bottHomotopy_apply]
  set r : ℝ := (y.val 0 : ℝ) with hr
  set t : ℝ := (x.val 0 : ℝ) with ht
  have hw : circleGenerator x = circlePoint t := rfl
  have h1' : bottBlendDiagonal 1 r t = rotationDiagonal r t := by
    rw [bottBlendDiagonal, sub_self, zero_mul, one_mul, zero_add]
  have h2 : bottBlendCorner 1 r t = rotationCorner r t := by
    rw [bottBlendCorner, sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul,
      zero_add]
  have h3 : (1 + (2 * rotationDiagonal r t - 1) / 1) / 2 = rotationDiagonal r t := by ring
  have hk : (rotationDiagonal r t : ℂ) =
      (cubeAlpha r : ℂ) * (conj (circlePoint t) * circlePoint t) := by
    rw [rotationDiagonal, Complex.ofReal_mul, ← Complex.mul_conj, mul_comm (circlePoint t)]
  change bottHomotopyValue i j (1 : ℝ) r t = _
  unfold bottHomotopyValue
  rw [bottRadius_one h0 h1, h1', h2, h3, hk, Complex.ofReal_one, div_one, div_one]
  have hc : conj (rotationCorner r t) = (Real.sqrt (cubeAlpha r) : ℂ) *
      (-(r : ℂ) * conj (circlePoint t) + (1 - (r : ℂ)) * circlePoint t) := by
    rw [rotationCorner, map_mul, map_add, map_mul, map_mul, map_neg, map_sub, map_one,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_conj]
  rw [hc, rotationCorner]
  fin_cases i <;> fin_cases j
  · change _ = (cubeAlpha r : ℂ) * (conj (circlePoint t) * circlePoint t)
    rfl
  · change _ = -(((Real.sqrt (cubeAlpha r) * r : ℝ) : ℂ) * circlePoint t) +
      ((Real.sqrt (cubeAlpha r) * (1 - r) : ℝ) : ℂ) * conj (circlePoint t)
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
    push_cast
    ring
  · change _ = -(((Real.sqrt (cubeAlpha r) * r : ℝ) : ℂ) * conj (circlePoint t)) +
      ((Real.sqrt (cubeAlpha r) * (1 - r) : ℝ) : ℂ) * circlePoint t
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
    push_cast
    ring
  · change _ = -((cubeAlpha r : ℂ) * (conj (circlePoint t) * circlePoint t))
    rfl

end Bost.Asymptotic
