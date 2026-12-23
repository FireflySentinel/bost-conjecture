module

public import Bost.Almost.DiracPhaseLocalized
public import Bost.Analytic.ClosedStarIdealQuotient
public import Bost.KK.Associativity.PositiveSign
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public noncomputable section

open LinearPMap ContinuousLinearMap Set
open scoped CStarAlgebra ComplexOrder

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "D" => E →L[ℂ] E

def hilbertCompactIdeal : OAI.Pureness.ClosedStarIdeal D where
  ideal := TwoSidedIdeal.mk' {T : D | IsCompactOperator T}
    isCompactOperator_zero (fun hA hB => hA.add hB) (fun hA => hA.neg)
    (fun {_ _} hB => isCompactOperator_mul_left _ hB)
    (fun {_ _} hA => isCompactOperator_mul_right hA _)
  star_mem := by
    intro T hT
    rw [TwoSidedIdeal.mem_mk'] at hT ⊢
    exact compact_star hT
  isClosed := by
    rw [TwoSidedIdeal.coe_mk']
    exact isClosed_setOfPred_isCompactOperator

local notation "J" => hilbertCompactIdeal (E := E)
def hilbertCalkinMap : D →⋆ₐ[ℂ] (J).Quotient := (J).quotientStarHom

local notation "q" => hilbertCalkinMap (E := E)

theorem hilbertCompactIdeal_mem (T : D) : T ∈ (J).ideal ↔ IsCompactOperator T := by
  simp only [hilbertCompactIdeal,TwoSidedIdeal.mem_mk']
  rfl

theorem hilbertCalkin_eq_zero (T : D) : q T = 0 ↔ IsCompactOperator T :=
  (J).quotientStarHom_eq_zero.trans (hilbertCompactIdeal_mem T)

theorem hilbertCalkin_nonneg_iff (T : D) : 0 ≤ q T ↔
    ∃ K : D, IsCompactOperator K ∧ (T+K).IsPositive := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
    obtain ⟨u,hu⟩ := (J).quotientMap_surjective v
    change q u = v at hu
    let K := star u*u-T
    have hK : q K = 0 := by change q (star u*u-T)=0; rw [_root_.map_sub,map_mul,map_star,hu,hv,sub_self]
    refine ⟨K,(hilbertCalkin_eq_zero K).mp hK,?_⟩
    change (T+(star u*u-T)).IsPositive
    rw [add_comm,sub_add_cancel]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mp (star_mul_self_nonneg _)
  · rintro ⟨K,hK,hT⟩
    have h := (J).quotientStarHom_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
    change 0 ≤ q (T+K) at h
    rwa [_root_.map_add,(hilbertCalkin_eq_zero K).mpr hK,add_zero] at h

variable {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

def phaseDenominator : D := cfc (fun r : ℝ => Real.sqrt (1-r)) (res hT-kernelProjection hT)

theorem phaseDenominator_lower :
    Real.sqrt (1-‖res hT-kernelProjection hT‖) • (1:D) ≤ phaseDenominator hT := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact le_of_eq (Subsingleton.elim _ _)
  let R := res hT-kernelProjection hT
  have hR : IsSelfAdjoint R := (isSelfAdjoint_res hT).sub (kernelProjection_isSelfAdjoint hT)
  have hf : Continuous (fun r : ℝ => Real.sqrt (1-r)) :=
    Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  change Real.sqrt (1-‖R‖) • (1:D) ≤ cfc (fun r : ℝ => Real.sqrt (1-r)) R
  rw [← Algebra.algebraMap_eq_smul_one]
  exact algebraMap_le_cfc _ _ R (fun r hr => Real.sqrt_le_sqrt (sub_le_sub_left
    ((le_abs_self r).trans (by rw [← Real.norm_eq_abs]; exact spectrum.norm_le_norm_of_mem hr)) _))
    hf.continuousOn hR

theorem phaseDenominator_mul_normalizer (hgap : ‖res hT-kernelProjection hT‖ < 1) :
    phaseDenominator hT * phaseNormalizer hT = 1 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  let R := res hT-kernelProjection hT
  let f (r : ℝ) := Real.sqrt (1-r)
  have hR : IsSelfAdjoint R := (isSelfAdjoint_res hT).sub (kernelProjection_isSelfAdjoint hT)
  have hf : Continuous f := Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  have hPos (r : ℝ) (hr : r ∈ spectrum ℝ R) : 0 < f r :=
    Real.sqrt_pos.2 (sub_pos.mpr ((le_abs_self r).trans_lt (by
      rw [← Real.norm_eq_abs]
      exact (spectrum.norm_le_norm_of_mem hr).trans_lt hgap)))
  change cfc f R*cfc (fun r => (f r)⁻¹) R = 1
  rw [← cfc_mul f (fun r => (f r)⁻¹) R hf.continuousOn
    (hf.continuousOn.inv₀ (fun r hr => (hPos r hr).ne')),← cfc_const_one ℝ R]
  exact cfc_congr fun r hr => mul_inv_cancel₀ (hPos r hr).ne'

theorem phaseDenominator_commute_btr : Commute (phaseDenominator hT) (btr hT) := by
  have hBR : Commute (btr hT) (res hT-kernelProjection hT) :=
    (commute_btr_res hT).sub_right (show Commute (btr hT) (kernelProjection hT) from
      (btr_mul_kernelProjection hT).trans (kernelProjection_mul_btr hT).symm)
  exact hBR.symm.cfc_real _

theorem phaseDenominator_commute_phase : Commute (phaseDenominator hT) (phase hT) := by
  apply (phaseDenominator_commute_btr hT).mul_right
  exact ((Commute.refl (res hT-kernelProjection hT)).cfc_real _).symm.cfc_real _

theorem phaseDenominator_mul_phase (hgap : ‖res hT-kernelProjection hT‖ < 1) :
    phaseDenominator hT*phase hT = btr hT := by
  rw [phase,← mul_assoc,(phaseDenominator_commute_btr hT).eq,mul_assoc,
    phaseDenominator_mul_normalizer hT hgap,mul_one]

theorem phase_anticommutator_positive_mod_compact [FiniteDimensional ℂ (pker T)]
    (hgap : ‖res hT-kernelProjection hT‖ < 1) (Y : D) (hY : IsSelfAdjoint Y)
    (h : ∃ K : D, IsCompactOperator K ∧ (btr hT*Y+Y*btr hT+K).IsPositive) :
    ∃ K : D, IsCompactOperator K ∧ (phase hT*Y+Y*phase hT+K).IsPositive := by
  let e := Real.sqrt (1-‖res hT-kernelProjection hT‖)
  have he : 0 < e := Real.sqrt_pos.2 (sub_pos.mpr hgap)
  let A := q (phaseDenominator hT)
  let S := q (phase hT)
  let X := q Y
  have hA : e • (1 : (J).Quotient) ≤ A := by
    have hh := (J).quotientStarHom_nonneg (sub_nonneg.mpr (phaseDenominator_lower hT))
    change 0 ≤ q (phaseDenominator hT-e • (1:D)) at hh
    change 0 ≤ q (phaseDenominator hT-(e:ℂ) • (1:D)) at hh
    rw [_root_.map_sub,_root_.map_smul,map_one] at hh
    exact sub_nonneg.mp hh
  have hS : IsSelfAdjoint S := by
    change star (q (phase hT)) = q (phase hT)
    rw [← map_star,(phase_isSelfAdjoint hT).star_eq]
  have hX : IsSelfAdjoint X := by
    change star (q Y) = q Y
    rw [←map_star,hY.star_eq]
  have hSq : S*S=1 := by
    change q (phase hT)*q (phase hT)=1
    rw [← map_mul,phase_square hT hgap,_root_.map_sub,map_one,(hilbertCalkin_eq_zero _).mpr (kernelProjection_compact hT),sub_zero]
  have hC : Commute S A := (phaseDenominator_commute_phase hT).symm.map (q)
  have hAS : A*S=q (btr hT) := by
    change q (phaseDenominator hT)*q (phase hT)=_
    rw [← map_mul,phaseDenominator_mul_phase hT hgap]
  have hPos : 0≤(A*S)*X+X*(A*S) := by
    rw [hAS,←map_mul,←map_mul,←_root_.map_add]
    exact (hilbertCalkin_nonneg_iff _).mpr h
  have hFin := Bost.KK.Associativity.localized_sign_anticommutator_nonneg
    A S X 1 e he hA hS hX (by rw [hSq,mul_one]) hC (Commute.one_right S) (Commute.one_right A)
    (by simpa only [one_mul,star_one,mul_one] using hPos)
  apply (hilbertCalkin_nonneg_iff _).mp
  rw [_root_.map_add,map_mul,map_mul]
  simpa only [one_mul,star_one,mul_one] using hFin

end Bost.Lafforgue.Dirac
