module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.Complex.Order

@[expose] public section

noncomputable section
open Set Filter Topology Real
open scoped ComplexOrder

namespace Bost.Asymptotic

variable {Q : Type*} [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]

def rootProfile (t : ℝ) : ℂ := (t : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ)

theorem continuous_rootProfile : Continuous rootProfile :=
  Complex.continuous_ofReal.mul (Complex.continuous_ofReal.comp
    (continuous_const.sub (continuous_id.pow 2)).sqrt)

theorem mul_eq_cfc_rootProfile (z : Q) (hzn : IsStarNormal z) (T : Q) (hT : 0 ≤ T)
    (hTn : ‖T‖ ≤ 1) (f : ℂ → ℂ) (hf : Continuous f) (hfT : cfc f z = T) (k : Q) (hk : 0 ≤ k)
    (hkT : Commute k T) (hsqk : k * k * (T * T) = T * T - T * T * (T * T)) :
    k * T = cfc (fun w => rootProfile (f w).re) z := by
  let α := rootProfile
  have hαc : Continuous α := continuous_rootProfile
  change k * T = cfc (fun w => α (f w).re) z
  have hTsa : IsSelfAdjoint T := .of_nonneg hT
  have : IsStarNormal T := hTsa.isStarNormal
  have hspecT (w : ℂ) (hw : w ∈ spectrum ℂ T) : w = (w.re : ℂ) ∧ 0 ≤ w.re ∧ w.re ≤ 1 := by
    have : Nontrivial Q := by
      by_contra h
      have : Subsingleton Q := not_nontrivial_iff_subsingleton.mp h
      rw [spectrum.of_subsingleton] at hw
      exact hw
    have h0 := spectrum_nonneg_of_nonneg hT hw
    obtain ⟨hre0, him0⟩ := Complex.nonneg_iff.mp h0
    have h1 := (spectrum.norm_le_norm_of_mem hw).trans hTn
    exact ⟨Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact him0.symm),
      hre0, (Complex.re_le_norm w).trans h1⟩
  have hcomp : cfc (fun w => α (f w).re) z = cfc (fun w => α w.re) T := by
    rw [← hfT]
    exact cfc_comp' (fun w => α w.re) f z (hαc.comp Complex.continuous_re).continuousOn
      hf.continuousOn hzn
  rw [hcomp]
  have hc0 : 0 ≤ cfc (fun w => α w.re) T := by
    refine cfc_nonneg fun w hw => ?_
    obtain ⟨-, h0, h1⟩ := hspecT w hw
    change 0 ≤ (w.re : ℂ) * (Real.sqrt (1 - w.re ^ 2) : ℂ)
    rw [← Complex.ofReal_mul]
    exact Complex.zero_le_real.mpr (mul_nonneg h0 (Real.sqrt_nonneg _))
  have hsq2 : cfc (fun w => α w.re) T * cfc (fun w => α w.re) T = k * T * (k * T) := by
    have e1 : k * T * (k * T) = T * T - T * T * (T * T) := by
      rw [← hsqk]
      rw [mul_assoc, ← mul_assoc T, ← hkT.eq]
      simp only [mul_assoc]
    have e2 : cfc (fun w => α w.re) T * cfc (fun w => α w.re) T =
        cfc (fun w : ℂ => w * w - w * w * (w * w)) T := by
      refine (cfc_mul (fun w : ℂ => α w.re) (fun w : ℂ => α w.re) T
        (hαc.comp Complex.continuous_re).continuousOn
        (hαc.comp Complex.continuous_re).continuousOn).symm.trans ?_
      refine cfc_congr fun w hw => ?_
      obtain ⟨hw1, h0, h1⟩ := hspecT w hw
      have hs : (Real.sqrt (1 - w.re ^ 2) : ℂ) * (Real.sqrt (1 - w.re ^ 2) : ℂ) =
          1 - (w.re : ℂ) ^ 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith)]
        push_cast
        ring
      change (w.re : ℂ) * (Real.sqrt (1 - w.re ^ 2) : ℂ) *
        ((w.re : ℂ) * (Real.sqrt (1 - w.re ^ 2) : ℂ)) = w * w - w * w * (w * w)
      rw [mul_mul_mul_comm, hs]
      conv_rhs => rw [hw1]
      ring
    rw [e1]
    refine e2.trans ?_
    rw [cfc_sub (fun w : ℂ => w * w) (fun w => w * w * (w * w)) T,
      cfc_mul (fun w : ℂ => w * w) (fun w => w * w) T, cfc_mul (fun w : ℂ => w) (fun w => w) T,
      cfc_id' ℂ T]
  have hkT0 : 0 ≤ k * T := hkT.mul_nonneg hk hT
  rw [← CFC.sqrt_mul_self (k * T) hkT0, ← hsq2, CFC.sqrt_mul_self _ hc0]

end Bost.Asymptotic
