module

public import Bost.KK.Associativity.NormalizedCombination

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open CStarAlgebra

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]


theorem skandalisCombination_local {m u X Y Z p : D}
    (hm : 0 ≤ m) (hm₁ : m ≤ 1) (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hmu : Commute m u)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hZ : IsSelfAdjoint Z)
    (hXm : Commute X m) (hXu : Commute X u) (hYm : Commute Y m) (hYu : Commute Y u)
    (hZm : Commute Z m) (hZu : Commute Z u) (hpm : Commute p m) (hpu : Commute p u)
    (hpH : Commute p ((m*u)*X+(m*(1-u))*Y+(1-m)*Z))
    (hXsq : u*(X*X-1)*star p=0) (hYsq : m*(Y*Y-1)*star p=0) (hZsq : (Z*Z-1)*star p=0)
    (hXY : 0 ≤ p*(m*(X*Y+Y*X))*star p) (hXZ : 0 ≤ p*(X*Z+Z*X)*star p)
    (hNeg : (1-u)*(p*(m*(Y*Z+Z*Y))*star p)⁻=0)
    (hZY : (1-m)*(Y*Z+Z*Y)=0) :
    let H := (m*u)*X+(m*(1-u))*Y+(1-m)*Z
    let S := normalizeCutoff H (1/3)
    p*(S*S)=p ∧ 0 ≤ p*(Y*S+S*Y)*star p ∧ 0 ≤ p*(Z*S+S*Z)*star p := by
  let a := m*u
  let b := m*(1-u)
  let c := 1-m
  obtain ⟨ha,hb,hc,hsum,hab,hac,hbc⟩ := weightedProduct_nonneg hm hu hm₁ hu₁ hmu
  have hXa : Commute X a := hXm.mul_right hXu
  have hXb : Commute X b := hXm.mul_right ((Commute.one_right X).sub_right hXu)
  have hXc : Commute X c := (Commute.one_right X).sub_right hXm
  have hYa : Commute Y a := hYm.mul_right hYu
  have hYb : Commute Y b := hYm.mul_right ((Commute.one_right Y).sub_right hYu)
  have hYc : Commute Y c := (Commute.one_right Y).sub_right hYm
  have hZa : Commute Z a := hZm.mul_right hZu
  have hZb : Commute Z b := hZm.mul_right ((Commute.one_right Z).sub_right hZu)
  have hZc : Commute Z c := (Commute.one_right Z).sub_right hZm
  have hpa : Commute p a := hpm.mul_right hpu
  have hpb : Commute p b := hpm.mul_right ((Commute.one_right p).sub_right hpu)
  have hpc : Commute p c := (Commute.one_right p).sub_right hpm
  have hxa : a*(X*X-1)*star p=0 := by
    change m*u*(X*X-1)*star p=0
    rw [mul_assoc m u, mul_assoc m (u*(X*X-1)),hXsq,mul_zero]
  have hyb : b*(Y*Y-1)*star p=0 := by
    change m*(1-u)*(Y*Y-1)*star p=0
    rw [((Commute.one_right m).sub_right hmu).eq,mul_assoc (1-u) m,mul_assoc (1-u) (m*(Y*Y-1)),hYsq,mul_zero]
  have hzc : c*(Z*Z-1)*star p=0 := by
    rw [mul_assoc,hZsq,mul_zero]
  have hxy : 0 ≤ p*(a*(X*Y+Y*X))*star p := by
    have hComm : Commute u (m*(X*Y+Y*X)) :=
      hmu.symm.mul_right ((hXu.symm.mul_right hYu.symm).add_right (hYu.symm.mul_right hXu.symm))
    have hh := weighted_local_nonneg u (m*(X*Y+Y*X)) p hu hComm hpu.symm hXY
    have he : u*(m*(X*Y+Y*X))=a*(X*Y+Y*X) := by rw [← mul_assoc,hmu.symm.eq]
    rwa [he] at hh
  have hxz : 0≤p*(a*(X*Z+Z*X))*star p :=
    weighted_local_nonneg a _ p ha ((hXa.symm.mul_right hZa.symm).add_right (hZa.symm.mul_right hXa.symm)) hpa.symm hXZ
  let L := p*(m*(Y*Z+Z*Y))*star p
  have hL : IsSelfAdjoint L := by
    change star (p*(m*(Y*Z+Z*Y))*star p)=p*(m*(Y*Z+Z*Y))*star p
    rw [star_mul,star_mul,star_mul,star_star,hm.isSelfAdjoint.star_eq,star_add,star_mul,star_mul,hY.star_eq,hZ.star_eq,add_comm (Z*Y)]
    rw [((hYm.symm.mul_right hZm.symm).add_right (hZm.symm.mul_right hYm.symm)).symm.eq]
    noncomm_ring
  have hU := (Commute.one_left p).sub_left hpu.symm
  have hUz : Commute (1-u) (m*(Y*Z+Z*Y)) :=
    (Commute.one_left _).sub_left (hmu.symm.mul_right ((hYu.symm.mul_right hZu.symm).add_right (hZu.symm.mul_right hYu.symm)))
  have hUp : Commute (1-u) (star p) := by
    have he := congrArg star hU.eq
    rw [star_mul,star_mul,star_sub,star_one,hu.isSelfAdjoint.star_eq] at he
    exact he.symm
  have hUL : Commute (1-u) L := (hU.mul_right hUz).mul_right hUp
  have hYZ := weighted_local_nonneg_of_annihilating_negPart (1-u) L (sub_nonneg.mpr hu₁) hL hUL hNeg
  have he : (1-u)*L=p*(b*(Y*Z+Z*Y))*star p := by
    dsimp only [L,b]
    calc
      _ = ((1-u)*p)*(m*(Y*Z+Z*Y))*star p := by noncomm_ring
      _ = (p*(1-u))*(m*(Y*Z+Z*Y))*star p := by rw [hU.eq]
      _ = p*(((1-u)*m)*(Y*Z+Z*Y))*star p := by noncomm_ring
      _ = _ := by rw [((Commute.one_right m).sub_right hmu).eq]
  have hyz : 0 ≤ p*(b*(Y*Z+Z*Y))*star p := he ▸ hYZ
  exact normalizedCombination_positive ha hb hc hsum hX hY hZ hXa hXb hXc hYa hYb hYc hZa hZb hZc
    hab.symm hac.symm hbc.symm hpH hpa hpb hpc hxa hyb hzc hxy hxz hyz hZY

end Bost.KK.Associativity
