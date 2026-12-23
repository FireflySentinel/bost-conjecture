module

public import Bost.Amenable.Asymptotic.WindingAngle
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Complex.Order

@[expose] public section

noncomputable section
open Set Filter Topology Real
open scoped ComplexOrder

namespace Bost.Asymptotic

variable {Q : Type*} [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]

theorem product_spectrum (X Y : Q) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hXn1 : ‖X‖ ≤ 1) (hYn1 : ‖Y‖ ≤ 1)
    (hXY : Commute X Y) (hXY0 : X * Y * (X * X + Y * Y - 1) = 0) :
    IsStarNormal (X + Complex.I • Y) ∧
      cfc (fun w : ℂ => (w.re : ℂ)) (X + Complex.I • Y) = X ∧
      cfc (fun w : ℂ => (w.im : ℂ)) (X + Complex.I • Y) = Y ∧
      ∀ w ∈ spectrum ℂ (X + Complex.I • Y), w ∈ quarterContour := by
  have hXsa : IsSelfAdjoint X := .of_nonneg hX0
  have hYsa : IsSelfAdjoint Y := .of_nonneg hY0
  let z := X + Complex.I • Y
  have hzstar : star z = X - Complex.I • Y := by
    rw [star_add, star_smul, hXsa.star_eq, hYsa.star_eq, Complex.star_def, Complex.conj_I, neg_smul,
      ← sub_eq_add_neg]
  have hzn : IsStarNormal z := ⟨by
    rw [hzstar]
    have h : Commute (Complex.I • Y) X := (hXY.symm).smul_left _
    exact ((Commute.refl X).sub_left h).add_right
      ((hXY.smul_right _).sub_left (Commute.refl _))⟩
  have hz2 : z + star z = (2 : ℂ) • X := by
    rw [hzstar, two_smul]
    change X + Complex.I • Y + (X - Complex.I • Y) = X + X
    abel
  have hz3 : z - star z = (2 * Complex.I) • Y := by
    rw [hzstar, two_mul, add_smul]
    change X + Complex.I • Y - (X - Complex.I • Y) = Complex.I • Y + Complex.I • Y
    abel
  have hre : cfc (fun w : ℂ => (w.re : ℂ)) z = X := by
    have h : (fun w : ℂ => (w.re : ℂ)) = fun w => (2 : ℂ)⁻¹ * (w + star w) := by
      funext w
      rw [Complex.star_def, Complex.add_conj]
      push_cast
      ring
    rw [h, cfc_const_mul (2 : ℂ)⁻¹ (fun w => w + star w) z, cfc_add z (fun w => w) (fun w => star w),
      cfc_id' ℂ z, cfc_star_id (R := ℂ) (a := z), hz2, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  have him : cfc (fun w : ℂ => (w.im : ℂ)) z = Y := by
    have h : (fun w : ℂ => (w.im : ℂ)) = fun w => (2 * Complex.I)⁻¹ * (w - star w) := by
      funext w
      rw [Complex.star_def, Complex.sub_conj]
      push_cast
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp
    rw [h, cfc_const_mul (2 * Complex.I)⁻¹ (fun w => w - star w) z,
      cfc_sub (fun w => w) (fun w => star w) z, cfc_id' ℂ z, cfc_star_id (R := ℂ) (a := z), hz3,
      smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]
  have hrec : Continuous fun w : ℂ => (w.re : ℂ) := Complex.continuous_ofReal.comp Complex.continuous_re
  have himc : Continuous fun w : ℂ => (w.im : ℂ) := Complex.continuous_ofReal.comp Complex.continuous_im
  have hspec (w : ℂ) (hw : w ∈ spectrum ℂ z) : w ∈ quarterContour := by
    have himg (f : ℂ → ℂ) (hf : Continuous f) : f w ∈ spectrum ℂ (cfc f z) := by
      rw [cfc_map_spectrum f z hzn hf.continuousOn]
      exact mem_image_of_mem f hw
    have hrange (a : Q) (ha : 0 ≤ a) (han : ‖a‖ ≤ 1) (r : ℝ) (hr : (r : ℂ) ∈ spectrum ℂ a) :
        0 ≤ r ∧ r ≤ 1 := by
      have : Nontrivial Q := by
        by_contra h
        have : Subsingleton Q := not_nontrivial_iff_subsingleton.mp h
        rw [spectrum.of_subsingleton] at hr
        exact hr
      have h0 := spectrum_nonneg_of_nonneg ha hr
      have h1 := spectrum.norm_le_norm_of_mem hr
      rw [Complex.norm_real] at h1
      exact ⟨Complex.zero_le_real.mp h0, (le_abs_self r).trans (h1.trans han)⟩
    have h1 := himg _ hrec
    rw [hre] at h1
    have h2 := himg _ himc
    rw [him] at h2
    refine ⟨hrange X hX0 hXn1 _ h1, hrange Y hY0 hYn1 _ h2, ?_⟩
    let f : ℂ → ℂ := fun w => (w.re : ℂ) * (w.im : ℂ) *
      ((w.re : ℂ) * (w.re : ℂ) + (w.im : ℂ) * (w.im : ℂ) - 1)
    have hfc : Continuous f :=
      (hrec.mul himc).mul (((hrec.mul hrec).add (himc.mul himc)).sub continuous_const)
    have hf0 : cfc f z = 0 := by
      have e : cfc f z = X * Y * (X * X + Y * Y - 1) := by
        rw [cfc_mul (fun w : ℂ => (w.re : ℂ) * (w.im : ℂ))
          (fun w : ℂ => (w.re : ℂ) * (w.re : ℂ) + (w.im : ℂ) * (w.im : ℂ) - 1) z
          (hrec.mul himc).continuousOn
          (((hrec.mul hrec).add (himc.mul himc)).sub continuous_const).continuousOn,
          cfc_mul _ _ z hrec.continuousOn himc.continuousOn,
          cfc_sub (fun w : ℂ => (w.re : ℂ) * (w.re : ℂ) + (w.im : ℂ) * (w.im : ℂ))
            (fun _ => (1 : ℂ)) z ((hrec.mul hrec).add (himc.mul himc)).continuousOn
            continuousOn_const,
          cfc_add z (fun w : ℂ => (w.re : ℂ) * (w.re : ℂ)) (fun w : ℂ => (w.im : ℂ) * (w.im : ℂ))
            (hrec.mul hrec).continuousOn (himc.mul himc).continuousOn,
          cfc_mul _ _ z hrec.continuousOn hrec.continuousOn,
          cfc_mul _ _ z himc.continuousOn himc.continuousOn, cfc_const_one ℂ z, hre, him]
      rw [e, hXY0]
    have h3 := himg f hfc
    rw [hf0] at h3
    have : Nontrivial Q := by
      by_contra h
      have : Subsingleton Q := not_nontrivial_iff_subsingleton.mp h
      rw [spectrum.of_subsingleton] at h3
      exact h3
    rw [spectrum.zero_eq] at h3
    have h4 : f w = 0 := h3
    have h5 : ((w.re * w.im * (w.re ^ 2 + w.im ^ 2 - 1) : ℝ) : ℂ) = 0 := by
      rw [← h4]
      simp only [f]
      push_cast
      ring
    exact_mod_cast h5
  exact ⟨hzn, hre, him, hspec⟩

end Bost.Asymptotic
