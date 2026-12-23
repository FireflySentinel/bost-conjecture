module

public import Bost.KK.Associativity.LocalNormalization
public import Bost.KK.Associativity.RightIdealSquare

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic CStarAlgebra
open scoped Ring CStarAlgebra

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

theorem positiveCutoff_commute_square (h : D) (d : ℝ) {p : D} (hp : Commute p (h*h)) :
    Commute p (positiveCutoff h d) := by
  let X := h*h-d • (1:D)
  have hX : Commute p X := hp.sub_right (by rw [← Algebra.algebraMap_eq_smul_one]; exact (Algebra.commute_algebraMap_left d p).symm)
  have hN : Commute p X⁻ := by
    rw [CFC.negPart_def,cfcₙ_eq_cfc (hf0 := by simp)]
    exact (hX.symm.cfc_real _).symm
  let R := h*h+X⁻
  have hR : Commute p R := hp.add_right hN
  change Commute p (CFC.sqrt R)
  by_cases hRpos : 0 ≤ R
  · rw [CFC.sqrt_eq_real_sqrt _ hRpos,cfcₙ_eq_cfc (hf0 := by simp)]
    exact (hR.symm.cfc_real _).symm
  · rw [CFC.sqrt_of_not_nonneg hRpos]
    exact Commute.zero_right _

omit [PartialOrder D] [StarOrderedRing D] in
theorem commute_inverse' {a b : D} (ha : IsUnit a) (h : Commute a b) : Commute a⁻¹ʳ b := by
  change a⁻¹ʳ*b=b*a⁻¹ʳ
  calc
    _ = a⁻¹ʳ*(b*a)*a⁻¹ʳ := by rw [mul_assoc a⁻¹ʳ (b*a),Ring.mul_inverse_cancel_right _ _ ha]
    _ = a⁻¹ʳ*(a*b)*a⁻¹ʳ := by rw [h.eq]
    _ = _ := by rw [Ring.inverse_mul_cancel_left _ _ ha]

theorem normalizeCutoff_commute (h : D) (hh : IsSelfAdjoint h) (d : ℝ) (hd : 0<d)
    {p : D} (hp : Commute p h) : Commute p (normalizeCutoff h d) :=
  ((commute_inverse' (positiveCutoff_isUnit hh hd) (positiveCutoff_commute h d hp).symm).symm).mul_right hp

theorem normalizeCutoff_anticommute (h p : D) (hh : IsSelfAdjoint h) (d : ℝ) (hd : 0<d)
    (hp : p*h=-(h*p)) : p*normalizeCutoff h d=-(normalizeCutoff h d*p) := by
  have hSq : Commute p (h*h) := by
    change p*(h*h)=(h*h)*p
    rw [← mul_assoc,hp,neg_mul,mul_assoc,hp,mul_neg,neg_neg,← mul_assoc]
  have hA := (commute_inverse' (positiveCutoff_isUnit hh hd) (positiveCutoff_commute_square h d hSq).symm).symm
  unfold normalizeCutoff
  rw [← mul_assoc,hA.eq,mul_assoc,hp,mul_neg,← mul_assoc]

def leftAnnihilatorRightIdeal (p : D) : ClosedRightIdeal D where
  submodule := (ContinuousLinearMap.mul ℂ D p).toLinearMap.ker
  isClosed := isClosed_singleton.preimage (ContinuousLinearMap.mul ℂ D p).continuous
  mul_mem_right {x} hx y := by
    change p*x=0 at hx
    change p*(x*y)=0
    rw [← mul_assoc,hx,zero_mul]

theorem normalizeCutoff_local_eq {h k p : D} (hh : IsSelfAdjoint h) (hk : IsSelfAdjoint k)
    (d : ℝ) (hd : 0<d) (hpH : Commute p h) (hpK : Commute p k) (hEq : p*h=p*k) :
    p*normalizeCutoff h d=p*normalizeCutoff k d := by
  let R := leftAnnihilatorRightIdeal p
  let N := R.normalizer
  let J := R.normalizerIdeal
  have hN (x : D) (hx : IsSelfAdjoint x) (hp : Commute p x) : x ∈ N := by
    have h₁ (y : D) (hy : y ∈ R.submodule) : x*y ∈ R.submodule := by
      change p*y=0 at hy
      change p*(x*y)=0
      rw [← mul_assoc,hp.eq,mul_assoc,hy,mul_zero]
    exact ⟨h₁,by intro y hy; rw [hx.star_eq]; exact h₁ y hy⟩
  let hN' : N := ⟨h,hN h hh hpH⟩
  let kN' : N := ⟨k,hN k hk hpK⟩
  let : PartialOrder N := CStarAlgebra.spectralOrder _
  let : StarOrderedRing N := CStarAlgebra.spectralOrderedRing _
  let : PartialOrder J.Quotient := CStarAlgebra.spectralOrder _
  let : StarOrderedRing J.Quotient := CStarAlgebra.spectralOrderedRing _
  have hHS : IsSelfAdjoint hN' := Subtype.ext hh.star_eq
  have hKS : IsSelfAdjoint kN' := Subtype.ext hk.star_eq
  let q := J.quotientStarHom
  have hDiff : hN'-kN' ∈ J.ideal := by
    apply (R.mem_normalizerIdeal _).mpr
    constructor
    · change p*(h-k)=0
      rw [mul_sub,hEq,sub_self]
    · change p*star (h-k)=0
      rw [star_sub,hh.star_eq,hk.star_eq,mul_sub,hEq,sub_self]
  have hQ : q hN'=q kN' := sub_eq_zero.mp (by rw [← map_sub]; exact J.quotientStarHom_eq_zero.mpr hDiff)
  have hMap : q (normalizeCutoff hN' d)=q (normalizeCutoff kN' d) := by
    rw [map_normalizeCutoff q _ hHS d hd,map_normalizeCutoff q _ hKS d hd,hQ]
  have hSub : normalizeCutoff hN' d-normalizeCutoff kN' d ∈ J.ideal :=
    J.quotientStarHom_eq_zero.mp (by rw [map_sub,hMap,sub_self])
  have hP := ((R.mem_normalizerIdeal _).mp hSub).1
  change p*(N.subtype (normalizeCutoff hN' d-normalizeCutoff kN' d))=0 at hP
  rw [map_sub,map_normalizeCutoff N.subtype _ hHS d hd,map_normalizeCutoff N.subtype _ hKS d hd] at hP
  change p*(normalizeCutoff h d-normalizeCutoff k d)=0 at hP
  exact sub_eq_zero.mp (by simpa only [mul_sub] using hP)

end Bost.KK.Associativity
