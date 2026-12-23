module

public import Bost.Analytic.CStarContractionPowers
public import Bost.Analytic.HilbertModuleCompactNondegenerate
public import Bost.Analytic.HilbertModulePositive

@[expose] public section

noncomputable section
open scoped CStarAlgebra

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M : HilbertModule ℂ B)

local notation "D" => M.adjointable
local instance finiteFrameOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance finiteFrameStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _



section FiniteFrame

variable {ι : Type*} [Fintype ι] (x : ι → M.V)

private def frameTotal : D := ∑ j, M.adjointableRankOne (x j) (x j)

private def frameScale : ℝ := 1/(‖M.frameTotal x‖+1)

private def frameContraction : D := (M.frameScale x : ℂ) • M.frameTotal x

private def frameComplement : D := 1-M.frameContraction x

local notation "H" => M.frameTotal x
local notation "r" => M.frameScale x
local notation "a" => M.frameContraction x
local notation "b" => M.frameComplement x

private theorem frameContraction_bounds : 0 ≤ a ∧ a ≤ 1 := by
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ => M.adjointableRankOne_self_nonneg _)
  have hc : 0 < ‖H‖+1 := by positivity
  have hR : 0 < r := one_div_pos.mpr hc
  have ha : 0 ≤ a := by
    change 0 ≤ ((r:ℝ):ℂ) • H
    obtain ⟨T,hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH
    apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr
    refine ⟨(Real.sqrt r : ℂ) • T,?_⟩
    rw [hT,star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_smul,
      ← Complex.ofReal_mul,Real.mul_self_sqrt hR.le]
  have haNorm : ‖a‖ ≤ 1 := by
    change ‖(r:ℂ) • H‖ ≤ 1
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    unfold frameScale
    rw [show (1/(‖H‖+1))*‖H‖=‖H‖/(‖H‖+1) by ring]
    exact (div_le_one hc).mpr (le_add_of_nonneg_right zero_le_one)
  exact ⟨ha,by simpa only [map_one] using
    (CStarAlgebra.norm_le_iff_le_algebraMap a zero_le_one ha).mp haNorm⟩

private theorem frameComplement_pow_rankOne (n : ℕ) :
    ∃ w : Fin n × ι → M.V,
      let u : D := ∑ j, M.adjointableRankOne (w j) (w j)
      0 ≤ u ∧ u ≤ 1 ∧ u=1-b^n := by
  classical
  let q := CFC.sqrt b
  have hR : 0 < r := one_div_pos.mpr (by positivity)
  obtain ⟨_,ha₁⟩ := M.frameContraction_bounds x
  have hb : 0 ≤ b := sub_nonneg.mpr ha₁
  have hQ : star q = q := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg b)).star_eq
  have hQ₂ : q*q = b := CFC.sqrt_mul_sqrt_self _ hb
  have hComm : Commute a b := (Commute.one_right a).sub_right (Commute.refl a)
  have hCommQ : Commute a q := by
    have hA : a = 1-b := by unfold frameComplement; abel
    rw [hA,← hQ₂]
    show (1-q*q)*q = q*(1-q*q)
    noncomm_ring
  have hQPow (n : ℕ) : q^n*q^n = b^n := by rw [← (Commute.refl q).mul_pow,hQ₂]
  have hBPos (n : ℕ) : 0 ≤ b^n := by
    have h := star_mul_self_nonneg (q^n)
    rwa [star_pow,hQ,hQPow] at h
  have hTel (n : ℕ) : (∑ i ∈ Finset.range n, a*b^i) = 1-b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,pow_succ,(hComm.pow_right n).eq]
      unfold frameComplement
      noncomm_ring
  have hSum (n : ℕ) (i : Fin n) :
      (∑ j, M.adjointableRankOne ((q^i.val).val ((Real.sqrt r : ℂ) • x j))
        ((q^i.val).val ((Real.sqrt r : ℂ) • x j))) = a*b^i.val := by
    have hqStar : star (q^i.val) = q^i.val := by rw [star_pow,hQ]
    have hScalar : star (Real.sqrt r : ℂ)*(Real.sqrt r : ℂ) = (r : ℂ) := by
      simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt hR.le]
    simp_rw [← M.adjointableRankOne_conjugate,M.adjointableRankOne_smul_self,hqStar,hScalar]
    rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.smul_sum]
    change (q^i.val)*a*(q^i.val) = a*b^i.val
    rw [← (hCommQ.pow_right i.val).eq,mul_assoc,hQPow]
  let w (p : Fin n × ι) : M.V := (q^p.1.val).val ((Real.sqrt r : ℂ) • x p.2)
  let u : D := ∑ p, M.adjointableRankOne (w p) (w p)
  have hu : u = 1-b^n := by
    change (∑ p : Fin n × ι, M.adjointableRankOne (w p) (w p)) = _
    rw [Fintype.sum_prod_type]
    simp_rw [w,hSum]
    exact (Fin.sum_univ_eq_sum_range (fun i => a*b^i) n).trans (hTel n)
  have hu₀ : 0 ≤ u := Finset.sum_nonneg (fun _ _ => M.adjointableRankOne_self_nonneg _)
  have hu₁ : u ≤ 1 := hu.symm ▸ sub_le_self _ (hBPos n)

  exact ⟨w,hu₀,hu₁,hu⟩

private theorem frameComplement_pow_approx (j : ι) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) (hn : (‖H‖+1)/ε^2 < n) : ‖(b^n).val (x j)‖ < ε := by
  classical
  obtain ⟨ha,ha₁⟩ := M.frameContraction_bounds x
  have hc : 0 < ‖H‖+1 := by positivity
  have hb : 0 ≤ b := sub_nonneg.mpr ha₁
  have hBStar : star b = b := (IsSelfAdjoint.of_nonneg hb).star_eq
  have hComm : Commute a b := (Commute.one_right a).sub_right (Commute.refl a)
  have hStar : star (b^n) = b^n := by rw [star_pow,hBStar]
  have hθ : M.adjointableRankOne (x j) (x j) ≤ H := Finset.single_le_sum
    (fun k _ => M.adjointableRankOne_self_nonneg (x k)) (Finset.mem_univ j)
  have hsv : ‖(b^n).val (x j)‖^2 ≤ ‖b^n*H*b^n‖ := by
    rw [← M.norm_adjointableRankOne_self,← M.adjointableRankOne_conjugate,hStar]
    apply CStarAlgebra.norm_le_norm_of_le_of_nonneg
    · simpa only [hStar] using star_right_conjugate_le_conjugate hθ (b^n)
    · simpa only [hStar] using star_right_conjugate_nonneg (M.adjointableRankOne_self_nonneg (x j)) (b^n)
  have hH' : H = ((‖H‖+1 : ℝ) : ℂ) • a := by
    unfold frameContraction
    rw [smul_smul,← Complex.ofReal_mul,show (‖H‖+1)*r = 1 by unfold frameScale; field_simp,Complex.ofReal_one,one_smul]
  have hDef : b^n*H*b^n = ((‖H‖+1 : ℝ) : ℂ) • (a*b^(n+n)) := by
    calc
      _ = b^n * (((‖H‖+1 : ℝ) : ℂ) • a) * b^n :=
        congrArg (fun y : D => b^n * y * b^n) hH'
      _ = _ := by
        rw [mul_smul_comm,smul_mul_assoc,← (hComm.pow_right n).eq,mul_assoc,← pow_add]
  have hNorm₁ := succ_mul_norm_mul_complement_pow_le a ha ha₁ (n+n)
  have hDenom : 0 < ((n+n : ℕ) : ℝ)+1 := by positivity
  have hNorm₂ : ‖a*b^(n+n)‖ ≤ 1 / (((n+n : ℕ) : ℝ)+1) := by
    rw [le_div_iff₀ hDenom,mul_comm]
    exact hNorm₁
  have hn' : ‖H‖+1 < (n : ℝ)*ε^2 := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hn
  have hn'' : ‖H‖+1 < ε^2 * (((n+n : ℕ) : ℝ)+1) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg ε]
  have hFinal : ‖(b^n).val (x j)‖^2 < ε^2 := hsv.trans_lt (by
    rw [hDef,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    refine (mul_le_mul_of_nonneg_left hNorm₂ hc.le).trans_lt ?_
    rw [show (‖H‖+1)*(1/(((n+n : ℕ) : ℝ)+1)) = (‖H‖+1)/(((n+n : ℕ) : ℝ)+1) by ring,
      div_lt_iff₀ hDenom]
    exact hn'' )
  exact lt_of_not_ge fun h => not_le_of_gt hFinal (pow_le_pow_left₀ hε.le h 2)


theorem exists_finiteFrame_approximation {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ w : Fin n × ι → M.V,
      let u : D := ∑ j, M.adjointableRankOne (w j) (w j)
      0 ≤ u ∧ u ≤ 1 ∧ ∀ j, ‖x j-u.val (x j)‖ < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((‖H‖+1)/ε^2)
  obtain ⟨w,hu₀,hu₁,hu⟩ := M.frameComplement_pow_rankOne x n
  refine ⟨n,w,hu₀,hu₁,fun j => ?_⟩
  have hErr : x j-(∑ i, M.adjointableRankOne (w i) (w i)).val (x j) = (b^n).val (x j) := by
    rw [hu]
    change x j-(x j-(b^n).val (x j)) = _
    abel
  rw [hErr]
  exact M.frameComplement_pow_approx x j hε n hn

end FiniteFrame

end Bost.Analytic.HilbertModule
