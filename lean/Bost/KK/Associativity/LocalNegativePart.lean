module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open CStarAlgebra
open scoped CStarAlgebra

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

theorem negPart_sandwich (a : D) (ha : IsSelfAdjoint a) :
    CFC.sqrt a⁻ * a * CFC.sqrt a⁻ = -(a⁻*a⁻) := by
  let n := a⁻
  let r := CFC.sqrt n
  have hn : 0≤n := CFC.negPart_nonneg a
  have hcomm : Commute a n := by
    rw [show n=a⁻ from rfl,CFC.negPart_def,cfcₙ_eq_cfc (hf0 := by simp)]
    exact ((Commute.refl a).cfc_real _).symm
  have hrComm : Commute a r := by
    rw [show r=CFC.sqrt n from rfl,CFC.sqrt_eq_real_sqrt _ hn,cfcₙ_eq_cfc (hf0 := by simp)]
    exact (hcomm.symm.cfc_real _).symm
  have hrr : r*r=n := CFC.sqrt_mul_sqrt_self n hn
  change r*a*r=-(n*n)
  calc
    _ = a*n := by rw [← hrComm.eq,mul_assoc,hrr]
    _ = _ := by
      have he := CFC.posPart_sub_negPart a ha
      have hh : (a⁺-a⁻)*n=-(n*n) := by rw [sub_mul,CFC.posPart_mul_negPart,zero_sub]
      exact he ▸ hh

theorem negPart_annihilates_of_sqrt_mem (a : D) (ha : IsSelfAdjoint a)
    (J : Set D) (hleft : ∀ x, x ∈ J → CFC.sqrt a⁻*x ∈ J)
    (hpos : ∀ x ∈ J, 0≤star x*a*x) (x : D) (hx : x ∈ J) :
    a⁻*x=0 := by
  let n := a⁻
  let r := CFC.sqrt n
  have hr : IsSelfAdjoint r := (CFC.sqrt_nonneg n).isSelfAdjoint
  have hn : IsSelfAdjoint n := (CFC.negPart_nonneg a).isSelfAdjoint
  have hh := hpos (r*x) (hleft x hx)
  have he : star (r*x)*a*(r*x) = -(star (n*x)*(n*x)) := by
    rw [star_mul,hr.star_eq,star_mul,hn.star_eq]
    calc
      _ = star x*(r*a*r)*x := by noncomm_ring
      _ = _ := by
        rw [negPart_sandwich a ha,mul_neg,neg_mul]
        congr 1
        simp only [mul_assoc,n]
  rw [he,neg_nonneg] at hh
  exact star_mul_self_eq_zero.mp (le_antisymm hh (star_mul_self_nonneg _))

theorem negPart_annihilates_of_local_nonneg (a p : D) (ha : IsSelfAdjoint a) (hp : Commute p a)
    (h : 0≤p*a*star p) : p*a⁻=0 := by
  let n := a⁻
  let r := CFC.sqrt n
  have hn : 0≤n := CFC.negPart_nonneg a
  have hPN : Commute p n := by
    rw [show n=a⁻ from rfl,CFC.negPart_def,cfcₙ_eq_cfc (hf0 := by simp)]
    exact (hp.symm.cfc_real _).symm
  have hPR : Commute p r := by
    rw [show r=CFC.sqrt n from rfl,CFC.sqrt_eq_real_sqrt _ hn,cfcₙ_eq_cfc (hf0 := by simp)]
    exact (hPN.symm.cfc_real _).symm
  have hr : IsSelfAdjoint r := (CFC.sqrt_nonneg n).isSelfAdjoint
  have hh := star_left_conjugate_nonneg h r
  have heq : star r*(p*a*star p)*r= -((p*n)*star (p*n)) := by
    rw [hr.star_eq,star_mul,hn.isSelfAdjoint.star_eq]
    have hR : star p*r=r*star p := by
      have he := congrArg star hPR.eq
      rw [star_mul,star_mul,hr.star_eq] at he
      exact he.symm
    calc
      _ = (r*p)*a*(star p*r) := by noncomm_ring
      _ = p*(r*a*r)*star p := by rw [← hPR.eq,hR]; noncomm_ring
      _ = _ := by
        rw [negPart_sandwich a ha,mul_neg,neg_mul]
        congr 1
        simp only [mul_assoc,n]
  rw [heq,neg_nonneg] at hh
  exact mul_star_self_eq_zero.mp (le_antisymm hh (mul_star_self_nonneg _))

end Bost.KK.Associativity
