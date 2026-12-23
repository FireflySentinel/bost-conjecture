module

public import Bost.Amenable.Asymptotic.ProductCompression
public import Bost.Amenable.Asymptotic.ProductSpectrum
public import Bost.Amenable.Asymptotic.ProductRoot
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Topology.Path

@[expose] public section

noncomputable section
open Set Filter Topology Real
open scoped ComplexOrder

namespace Bost.Asymptotic

variable {Q : Type*} [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]

theorem spectrum_positive_contraction (m : Q) (hm : 0 ≤ m) (hmn : ‖m‖ ≤ 1) (w : ℂ)
    (hw : w ∈ spectrum ℂ m) : w = (w.re : ℂ) ∧ 0 ≤ w.re ∧ w.re ≤ 1 := by
  have : Nontrivial Q := by
    by_contra h
    have : Subsingleton Q := not_nontrivial_iff_subsingleton.mp h
    rw [spectrum.of_subsingleton] at hw
    exact hw
  have h0 := spectrum_nonneg_of_nonneg hm hw
  obtain ⟨hre0, him0⟩ := Complex.nonneg_iff.mp h0
  have h1 := (spectrum.norm_le_norm_of_mem hw).trans hmn
  exact ⟨Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact him0.symm),
    hre0, (Complex.re_le_norm w).trans h1⟩

omit [PartialOrder Q] [StarOrderedRing Q] in
theorem expUnitary_cfc (z : Q) (hz : IsStarNormal z) (f : ℂ → ℂ) (hf : Continuous f)
    (a : selfAdjoint Q) (ha : (a : Q) = cfc f z) :
    (selfAdjoint.expUnitary a : Q) = cfc (fun w => Complex.exp (Complex.I * f w)) z := by
  rw [selfAdjoint.expUnitary_coe, ha, ← cfc_const_mul Complex.I f z hf.continuousOn,
    ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
    ← cfc_comp' NormedSpace.exp (fun w => Complex.I * f w) z
      NormedSpace.exp_continuous.continuousOn (continuous_const.mul hf).continuousOn hz,
    Complex.exp_eq_exp_ℂ]

theorem exists_unitary_path_product (m n p q : Q) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hsq : m * m + n * n = 1) (hmn : Commute m n) (hmp : Commute m p) (hmq : Commute m q)
    (hnp : Commute n p) (hnq : Commute n q) (hp : m * (p * p - p) = 0)
    (hps : m * (star p - p) = 0) (hq : n * (q * q - q) = 0) (hqs : n * (star q - q) = 0)
    (hpq : n * (p * q - q * p) = 0) :
    ∃ γ : Path ((cfc (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) m - 1) * p * q + 1)
        (m * (2 * p - 1) + Complex.I • (n * (2 * q - 1))),
      ∀ s, γ s ∈ unitary Q ∧
        γ s ∈ (StarAlgebra.adjoin ℂ {m, n, m * p, n * q}).topologicalClosure := by
  have msa : IsSelfAdjoint m := .of_nonneg hm
  have nsa : IsSelfAdjoint n := .of_nonneg hn
  have : IsStarNormal m := msa.isStarNormal
  have hmnorm : ‖m‖ ≤ 1 := by
    have h1 : ‖m * m‖ ≤ 1 := by
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ msa.mul_self_nonneg).mpr ?_
      rw [← hsq]
      exact le_add_of_nonneg_right nsa.mul_self_nonneg
    rw [msa.norm_mul_self] at h1
    nlinarith [norm_nonneg m]
  have hnnorm : ‖n‖ ≤ 1 := by
    have h1 : ‖n * n‖ ≤ 1 := by
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ nsa.mul_self_nonneg).mpr ?_
      rw [← hsq]
      exact le_add_of_nonneg_left msa.mul_self_nonneg
    rw [nsa.norm_mul_self] at h1
    nlinarith [norm_nonneg n]
  obtain ⟨-, hX0, hXn1, hXm, hκX⟩ := compression_facts m p hm hmnorm hmp hp hps
  obtain ⟨-, hY0, hYn1, hYn, -⟩ := compression_facts n q hn hnnorm hnq hq hqs
  have hXmc : Commute m (m * p) := (Commute.refl m).mul_right hmp
  have hXnc : Commute n (m * p) := hmn.symm.mul_right hnp
  have hYmc : Commute m (n * q) := hmn.mul_right hmq
  have hYnc : Commute n (n * q) := (Commute.refl n).mul_right hnq
  have hXY : Commute (m * p) (n * q) := by
    change m * p * (n * q) = n * q * (m * p)
    have h1 : m * p * (n * q) = m * n * (p * q) := by
      rw [mul_assoc, ← mul_assoc p, ← hnp.eq]
      simp only [mul_assoc]
    have h2 : n * q * (m * p) = m * n * (q * p) := by
      rw [mul_assoc, ← mul_assoc q, ← hmq.eq, hmn.eq]
      simp only [mul_assoc]
    rw [h1, h2, ← sub_eq_zero, ← mul_sub, mul_assoc, hpq, mul_zero]
  have hXY0 : m * p * (n * q) * (m * p * (m * p) + n * q * (n * q) - 1) = 0 := by
    have h1 : m * p * (n * q) * (m * (m * p - m)) = 0 := by
      have h : m * p * (m * (m * p - m)) = 0 := by
        rw [← mul_assoc, ← hXmc.eq, mul_assoc m (m * p), mul_sub (m * p), hXm, hXmc.eq, sub_self,
          mul_zero]
      rw [hXY.eq, mul_assoc, h, mul_zero]
    have h2 : m * p * (n * q) * (n * (n * q - n)) = 0 := by
      have h : n * q * (n * (n * q - n)) = 0 := by
        rw [← mul_assoc, ← hYnc.eq, mul_assoc n (n * q), mul_sub (n * q), hYn, hYnc.eq, sub_self,
          mul_zero]
      rw [mul_assoc, h, mul_zero]
    have h : m * p * (m * p) + n * q * (n * q) - 1 = m * (m * p - m) + n * (n * q - n) := by
      rw [hXm, hYn, ← hsq, mul_sub m, mul_sub n]
      abel
    rw [h, mul_add, h1, h2, add_zero]
  obtain ⟨hzn, hre, him, hspec⟩ := product_spectrum (m * p) (n * q) hX0 hY0 hXn1 hYn1 hXY hXY0
  set z := m * p + Complex.I • (n * q) with hz
  have hrec : Continuous fun w : ℂ => (w.re : ℂ) := Complex.continuous_ofReal.comp Complex.continuous_re
  have himc : Continuous fun w : ℂ => (w.im : ℂ) := Complex.continuous_ofReal.comp Complex.continuous_im
  have hrec2 : Continuous fun w : ℂ => rootProfile w.re :=
    continuous_rootProfile.comp Complex.continuous_re
  have himc2 : Continuous fun w : ℂ => rootProfile w.im :=
    continuous_rootProfile.comp Complex.continuous_im
  have hm2 : n * n = 1 - m * m := by rw [← hsq]; abel
  have hn2 : m * m = 1 - n * n := by rw [← hsq]; abel
  have hnX : n * (m * p) = cfc (fun w : ℂ => rootProfile w.re) z := by
    refine (mul_eq_cfc_rootProfile z hzn (m * p) hX0 hXn1 _ hrec hre n hn hXnc ?_).trans
      (cfc_congr fun w _ => by rw [Complex.ofReal_re])
    have h : m * m * (m * p * (m * p)) = m * p * (m * p) * (m * p * (m * p)) := by
      have e : m * (m * p) * (m * (m * p)) = m * m * (m * p * (m * p)) := by
        rw [mul_assoc m (m * p), ← mul_assoc (m * p) m, ← hXmc.eq]
        simp only [mul_assoc]
      rw [← e, ← hXm]
    rw [hm2, sub_mul, one_mul, h]
  have hmY : m * (n * q) = cfc (fun w : ℂ => rootProfile w.im) z := by
    refine (mul_eq_cfc_rootProfile z hzn (n * q) hY0 hYn1 _ himc him m hm hYmc ?_).trans
      (cfc_congr fun w _ => by rw [Complex.ofReal_re])
    have h : n * n * (n * q * (n * q)) = n * q * (n * q) * (n * q * (n * q)) := by
      have e : n * (n * q) * (n * (n * q)) = n * n * (n * q * (n * q)) := by
        rw [mul_assoc n (n * q), ← mul_assoc (n * q) n, ← hYnc.eq]
        simp only [mul_assoc]
      rw [← e, ← hYn]
    rw [hn2, sub_mul, one_mul, h]
  have hg₁ : cfc contourMap z = (2 : ℂ) • (m * p * (m * p)) + (2 : ℂ) • (n * q * (n * q)) - 1 -
      (2 * Complex.I) • (n * (m * p) - m * (n * q)) := by
    have c1 : Continuous fun w : ℂ => 2 * ((w.re : ℂ) * (w.re : ℂ)) :=
      continuous_const.mul (hrec.mul hrec)
    have c2 : Continuous fun w : ℂ => 2 * ((w.im : ℂ) * (w.im : ℂ)) :=
      continuous_const.mul (himc.mul himc)
    have c3 : Continuous fun w : ℂ => (2 * Complex.I) * (rootProfile w.re - rootProfile w.im) :=
      continuous_const.mul (hrec2.sub himc2)
    have e1 : cfc (fun w : ℂ => 2 * ((w.re : ℂ) * (w.re : ℂ))) z =
        (2 : ℂ) • (m * p * (m * p)) := by
      rw [cfc_const_mul (2 : ℂ) (fun w : ℂ => (w.re : ℂ) * (w.re : ℂ)) z
        (hrec.mul hrec).continuousOn, cfc_mul _ _ z hrec.continuousOn hrec.continuousOn, hre]
    have e2 : cfc (fun w : ℂ => 2 * ((w.im : ℂ) * (w.im : ℂ))) z =
        (2 : ℂ) • (n * q * (n * q)) := by
      rw [cfc_const_mul (2 : ℂ) (fun w : ℂ => (w.im : ℂ) * (w.im : ℂ)) z
        (himc.mul himc).continuousOn, cfc_mul _ _ z himc.continuousOn himc.continuousOn, him]
    have e3 : cfc (fun w : ℂ => (2 * Complex.I) * (rootProfile w.re - rootProfile w.im)) z =
        (2 * Complex.I) • (n * (m * p) - m * (n * q)) := by
      rw [cfc_const_mul (2 * Complex.I) (fun w : ℂ => rootProfile w.re - rootProfile w.im) z
        (hrec2.sub himc2).continuousOn, cfc_sub (fun w : ℂ => rootProfile w.re)
        (fun w : ℂ => rootProfile w.im) z hrec2.continuousOn himc2.continuousOn, ← hnX, ← hmY]
    change cfc (fun w : ℂ => 2 * ((w.re : ℂ) * (w.re : ℂ)) + 2 * ((w.im : ℂ) * (w.im : ℂ)) - 1 -
      (2 * Complex.I) * (rootProfile w.re - rootProfile w.im)) z = _
    rw [cfc_sub (fun w : ℂ => 2 * ((w.re : ℂ) * (w.re : ℂ)) + 2 * ((w.im : ℂ) * (w.im : ℂ)) - 1)
      (fun w : ℂ => (2 * Complex.I) * (rootProfile w.re - rootProfile w.im)) z
      ((c1.add c2).sub continuous_const).continuousOn c3.continuousOn,
      cfc_sub (fun w : ℂ => 2 * ((w.re : ℂ) * (w.re : ℂ)) + 2 * ((w.im : ℂ) * (w.im : ℂ)))
        (fun _ => (1 : ℂ)) z (c1.add c2).continuousOn continuousOn_const,
      cfc_add z _ _ c1.continuousOn c2.continuousOn, cfc_const_one ℂ z, e1, e2, e3]
  have hg₁v : (m - Complex.I • n) * (m * (2 * p - 1) + Complex.I • (n * (2 * q - 1))) =
      cfc contourMap z := by
    have hu : m * (2 * p - 1) + Complex.I • (n * (2 * q - 1)) =
        (2 : ℂ) • (m * p) + (2 * Complex.I) • (n * q) - (m + Complex.I • n) := by
      have e (a b : Q) : a * (2 * b - 1) = (2 : ℂ) • (a * b) - a := by
        rw [mul_sub, mul_one, two_mul, mul_add, two_smul]
      rw [e, e, smul_sub, smul_smul, mul_comm Complex.I]
      abel
    have hmX : m * (m * p) = m * p * (m * p) := hXm.symm
    have hnY : n * (n * q) = n * q * (n * q) := hYn.symm
    rw [hg₁, hu]
    simp only [mul_sub m, mul_sub (Complex.I • n), mul_add m, mul_add (Complex.I • n), sub_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
    rw [hmX, hnY, hmn.eq, ← hsq]
    have hI : (2 * Complex.I * Complex.I : ℂ) = -2 := by
      rw [mul_assoc, Complex.I_mul_I]
      ring
    simp only [hI, Complex.I_mul_I]
    module
  have hg₁U : cfc contourMap z ∈ unitary Q :=
    (cfc_unitary_iff contourMap z hzn continuous_contourMap.continuousOn).mpr fun w hw =>
      star_contourMap_mul (hspec w hw)
  obtain ⟨θ, hθc, hθ⟩ := exists_windingAngle
  let θc : ℂ → ℂ := fun w => (θ w : ℂ)
  have hθcc : Continuous θc := Complex.continuous_ofReal.comp hθc
  let h : selfAdjoint Q := ⟨cfc θc z, by
    change star (cfc θc z) = cfc θc z
    rw [← cfc_star θc z]
    exact cfc_congr fun w _ => Complex.conj_ofReal _⟩
  have hκc := continuous_productPhase
  have hF : (cfc (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) m - 1) * p * q + 1 =
      cfc (fun w : ℂ => productPhase w * ((w.im : ℂ) * (w.im : ℂ)) + 1) z := by
    have h1 : cfc (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) m - 1 =
        cfc productPhase m * (n * n) := by
      have e1 : cfc (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) m - 1 =
          cfc (fun w : ℂ => productPhase w * (1 - w * w)) m := by
        rw [← cfc_const_one ℂ m, ← cfc_sub (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w)))
          (fun _ => (1 : ℂ)) m]
        refine cfc_congr fun w hw => ?_
        obtain ⟨hw1, h0, h1⟩ := spectrum_positive_contraction m hm hmnorm w hw
        have hqm := phaseQuotient_mul w.re (by linarith)
        rw [← hw1, pow_two] at hqm
        change Complex.exp (2 * π * Complex.I * (1 - w)) - 1 = productPhase w * (1 - w * w)
        rw [productPhase_of_mem w h0 h1, hqm]
        refine congrArg (· - 1) ?_
        rw [mul_sub, mul_one, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg]
      have e2 : cfc (fun w : ℂ => productPhase w * (1 - w * w)) m =
          cfc productPhase m * (1 - m * m) := by
        rw [cfc_mul productPhase (fun w => 1 - w * w) m hκc.continuousOn,
          cfc_sub (fun _ : ℂ => (1 : ℂ)) (fun w => w * w) m, cfc_const_one ℂ m,
          cfc_mul (fun w : ℂ => w) (fun w => w) m, cfc_id' ℂ m]
      rw [e1, e2, hm2]
    have h3 : (cfc (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) m - 1) * p * q =
        cfc productPhase (m * p) * (n * q * (n * q)) := by
      have e : cfc productPhase m * (n * n) * p * q = cfc productPhase m * p * (n * (n * q)) := by
        rw [mul_assoc (cfc productPhase m), mul_assoc (cfc productPhase m),
          mul_assoc (cfc productPhase m)]
        refine congrArg (cfc productPhase m * ·) ?_
        rw [(hnp.mul_left hnp).eq]
        simp only [mul_assoc]
      rw [h1, e, hκX, hYn]
    have h4 : cfc productPhase (m * p) = cfc productPhase z := by
      rw [← hre, ← cfc_comp' productPhase (fun w : ℂ => (w.re : ℂ)) z hκc.continuousOn
        hrec.continuousOn hzn]
      exact cfc_congr fun w _ => by
        change phaseQuotient (projIcc (0 : ℝ) 1 zero_le_one (w.re : ℂ).re) = productPhase w
        rw [Complex.ofReal_re]
        rfl
    rw [h3, h4, cfc_add z (fun w : ℂ => productPhase w * ((w.im : ℂ) * (w.im : ℂ)))
      (fun _ => (1 : ℂ)) (hκc.mul (himc.mul himc)).continuousOn continuousOn_const,
      cfc_mul productPhase (fun w : ℂ => (w.im : ℂ) * (w.im : ℂ)) z hκc.continuousOn,
      cfc_mul _ _ z himc.continuousOn himc.continuousOn, him, cfc_const_one ℂ z]
  have hg₂ : cfc (fun w : ℂ => productPhase w * ((w.im : ℂ) * (w.im : ℂ)) + 1) z =
      cfc contourMap z * (selfAdjoint.expUnitary h : Q) := by
    have hexpc : Continuous fun w : ℂ => Complex.exp (Complex.I * θc w) :=
      Complex.continuous_exp.comp (continuous_const.mul hθcc)
    rw [expUnitary_cfc z hzn θc hθcc h rfl, ← cfc_mul contourMap
      (fun w : ℂ => Complex.exp (Complex.I * θc w)) z continuous_contourMap.continuousOn
      hexpc.continuousOn]
    refine cfc_congr fun w hw => ?_
    have hwc := hspec w hw
    exact productPhase_eq_contourMap_mul hwc (hθ w hwc).1 (hθ w hwc).2.1 (hθ w hwc).2.2
  have hac : Continuous fun w : ℂ => (arccos w.re : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_arccos.comp Complex.continuous_re)
  let k : selfAdjoint Q := ⟨cfc (fun w : ℂ => (arccos w.re : ℂ)) m, by
    change star (cfc (fun w : ℂ => (arccos w.re : ℂ)) m) = _
    rw [← cfc_star (fun w : ℂ => (arccos w.re : ℂ)) m]
    exact cfc_congr fun w _ => Complex.conj_ofReal _⟩
  have hk : (selfAdjoint.expUnitary k : Q) = m + Complex.I • n := by
    let β : ℂ → ℂ := fun w => (Real.sqrt (1 - w.re ^ 2) : ℂ)
    have hβc : Continuous β := Complex.continuous_ofReal.comp
      (continuous_const.sub (Complex.continuous_re.pow 2)).sqrt
    have hβ0 : 0 ≤ cfc β m := cfc_nonneg fun w _ => Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
    have hβsq : cfc β m * cfc β m = n * n := by
      rw [← cfc_mul β β m hβc.continuousOn hβc.continuousOn, hm2]
      have e : cfc (fun w => β w * β w) m = cfc (fun w : ℂ => 1 - w * w) m := by
        refine cfc_congr fun w hw => ?_
        obtain ⟨hw1, h0, h1⟩ := spectrum_positive_contraction m hm hmnorm w hw
        change (Real.sqrt (1 - w.re ^ 2) : ℂ) * (Real.sqrt (1 - w.re ^ 2) : ℂ) = 1 - w * w
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith)]
        conv_rhs => rw [hw1]
        push_cast
        ring
      rw [e, cfc_sub (fun _ : ℂ => (1 : ℂ)) (fun w => w * w) m, cfc_const_one ℂ m,
        cfc_mul (fun w : ℂ => w) (fun w => w) m, cfc_id' ℂ m]
    have hβn : cfc β m = n := by
      rw [← CFC.sqrt_mul_self (cfc β m) hβ0, hβsq, CFC.sqrt_mul_self n hn]
    have e : cfc (fun w : ℂ => Complex.exp (Complex.I * (arccos w.re : ℂ))) m =
        cfc (fun w : ℂ => w + Complex.I * β w) m := by
      refine cfc_congr fun w hw => ?_
      obtain ⟨hw1, h0, h1⟩ := spectrum_positive_contraction m hm hmnorm w hw
      rw [exp_arccos_mul_I (by linarith) h1]
      conv_rhs => rw [hw1]
      change (w.re : ℂ) + (Real.sqrt (1 - w.re ^ 2) : ℂ) * Complex.I =
        (w.re : ℂ) + Complex.I * (Real.sqrt (1 - (w.re : ℂ).re ^ 2) : ℂ)
      rw [Complex.ofReal_re, mul_comm Complex.I]
    rw [expUnitary_cfc m msa.isStarNormal _ hac k rfl, e,
      cfc_add m (fun w : ℂ => w) (fun w => Complex.I * β w) continuousOn_id
      (continuous_const.mul hβc).continuousOn, cfc_id' ℂ m, cfc_const_mul Complex.I β m
      hβc.continuousOn, hβn]
  have hu₁ : (selfAdjoint.expUnitary k : Q) * cfc contourMap z =
      m * (2 * p - 1) + Complex.I • (n * (2 * q - 1)) := by
    have hv : (m + Complex.I • n) * (m - Complex.I • n) = 1 := by
      rw [add_mul, mul_sub m, mul_sub (Complex.I • n), smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, hmn.eq,
        sub_neg_eq_add, ← hsq]
      abel
    rw [hk, ← hg₁v, ← mul_assoc, hv, one_mul]
  have hexpc : Continuous fun a : selfAdjoint Q => (selfAdjoint.expUnitary a : Q) :=
    continuous_subtype_val.comp selfAdjoint.continuous_expUnitary
  let γ₁ : Path ((cfc (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) m - 1) * p * q + 1)
      (cfc contourMap z) :=
    { toFun := fun s => cfc contourMap z * (selfAdjoint.expUnitary ((1 - (s : ℝ)) • h) : Q)
      continuous_toFun := continuous_const.mul
        (hexpc.comp ((continuous_const.sub continuous_subtype_val).smul continuous_const))
      source' := by
        rw [Set.Icc.coe_zero, sub_zero, one_smul, ← hg₂, hF]
      target' := by
        rw [Set.Icc.coe_one, sub_self, zero_smul, selfAdjoint.expUnitary_zero, OneMemClass.coe_one,
          mul_one] }
  let γ₂ : Path (cfc contourMap z) (m * (2 * p - 1) + Complex.I • (n * (2 * q - 1))) :=
    { toFun := fun s => (selfAdjoint.expUnitary ((s : ℝ) • k) : Q) * cfc contourMap z
      continuous_toFun :=
        (hexpc.comp (continuous_subtype_val.smul continuous_const)).mul continuous_const
      source' := by
        rw [Set.Icc.coe_zero, zero_smul, selfAdjoint.expUnitary_zero, OneMemClass.coe_one, one_mul]
      target' := by rw [Set.Icc.coe_one, one_smul, hu₁] }
  refine ⟨γ₁.trans γ₂, fun s => ?_⟩
  let W := (StarAlgebra.adjoin ℂ {m, n, m * p, n * q}).topologicalClosure
  have hWc : IsClosed (W : Set Q) := StarSubalgebra.isClosed_topologicalClosure _
  have hgen (a : Q) (ha : a ∈ ({m, n, m * p, n * q} : Set Q)) : a ∈ W :=
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ha)
  have hmW : m ∈ W := hgen m (Or.inl rfl)
  have hXW : m * p ∈ W := hgen _ (Or.inr (Or.inr (Or.inl rfl)))
  have hYW : n * q ∈ W := hgen _ (Or.inr (Or.inr (Or.inr rfl)))
  have hzW : z ∈ W := add_mem hXW (SMulMemClass.smul_mem _ hYW)
  have hel (a : Q) (ha : a ∈ W) (f : ℂ → ℂ) : cfc f a ∈ W :=
    StarAlgebra.elemental.le_of_mem hWc ha (cfc_mem_elemental f a)
  have hexpW (a : selfAdjoint Q) (ha : (a : Q) ∈ W) : (selfAdjoint.expUnitary a : Q) ∈ W := by
    have : IsStarNormal (a : Q) := a.property.isStarNormal
    have : IsStarNormal (Complex.I • (a : Q)) := inferInstance
    rw [selfAdjoint.expUnitary_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ)]
    exact hel _ (SMulMemClass.smul_mem _ ha) _
  have hsmulW (r : ℝ) (a : selfAdjoint Q) (ha : (a : Q) ∈ W) : ((r • a : selfAdjoint Q) : Q) ∈ W := by
    rw [selfAdjoint.val_smul, ← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ ha
  have hU₁W : cfc contourMap z ∈ W := hel z hzW contourMap
  have h1 : ∀ t, γ₁ t ∈ unitary Q ∧ γ₁ t ∈ W := fun t =>
    ⟨mul_mem hg₁U (selfAdjoint.expUnitary _).property,
      mul_mem hU₁W (hexpW _ (hsmulW _ h (hel z hzW θc)))⟩
  have h2 : ∀ t, γ₂ t ∈ unitary Q ∧ γ₂ t ∈ W := fun t =>
    ⟨mul_mem (selfAdjoint.expUnitary _).property hg₁U,
      mul_mem (hexpW _ (hsmulW _ k (hel m hmW _))) hU₁W⟩
  rw [Path.trans_apply]
  split
  · exact h1 _
  · exact h2 _

end Bost.Asymptotic
