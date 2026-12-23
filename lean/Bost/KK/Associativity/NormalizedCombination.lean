module

public import Bost.KK.Associativity.ThreeWeightAlgebra
public import Bost.KK.Associativity.LocalNormalization
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open CStarAlgebra

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

theorem weighted_local_nonneg (a x p : D) (ha : 0≤a)
    (hAx : Commute a x) (hAp : Commute a p) (hx : 0≤p*x*star p) :
    0≤p*(a*x)*star p := by
  have haP : Commute a (star p) := by
    have h := congrArg star hAp.eq
    rw [star_mul,star_mul,ha.isSelfAdjoint.star_eq] at h
    exact h.symm
  have hC := (hAp.mul_right hAx).mul_right haP
  have hh : 0≤a*(p*x*star p) := hC.mul_nonneg ha hx
  have he : a*(p*x*star p)=p*(a*x)*star p := by
    calc
      _ = (a*p)*x*star p := by noncomm_ring
      _ = _ := by rw [hAp.eq,mul_assoc p a]
  exact he ▸ hh

theorem weighted_local_nonneg_of_annihilating_negPart (a x : D) (ha : 0≤a)
    (hx : IsSelfAdjoint x) (hax : Commute a x) (hN : a*x⁻=0) :
    0≤a*x := by
  have hP : Commute a (x⁺) := by
    rw [CFC.posPart_def,cfcₙ_eq_cfc (hf0 := by simp)]
    exact (hax.symm.cfc_real _).symm
  have h : 0≤a*x⁺ := hP.mul_nonneg ha (CFC.posPart_nonneg _)
  rw [← CFC.posPart_sub_negPart x hx,mul_sub,hN,sub_zero]
  exact h

theorem weightedProduct_nonneg {m u : D} (hm : 0≤m) (hu : 0≤u) (hm₁ : m≤1) (hu₁ : u≤1)
    (hmu : Commute m u) :
    let a := m*u
    let b := m*(1-u)
    let c := 1-m
    0≤a ∧ 0≤b ∧ 0≤c ∧ a+b+c=1 ∧ Commute a b ∧ Commute a c ∧ Commute b c := by
  let a := m*u
  let b := m*(1-u)
  let c := 1-m
  have hB := (Commute.one_right m).sub_right hmu
  have hC := (Commute.one_left m).sub_left (Commute.refl m)
  refine ⟨hmu.mul_nonneg hm hu,hB.mul_nonneg hm (sub_nonneg.mpr hu₁),sub_nonneg.mpr hm₁,?_,?_,?_,?_⟩
  · rw [mul_sub,mul_one]
    abel
  · exact ((Commute.refl m).mul_right hB).mul_left
      (hmu.symm.mul_right ((Commute.one_right u).sub_right (Commute.refl u)))
  · exact (hC.mul_right ((Commute.one_left u).sub_left hmu)).symm
  · exact (hC.mul_right ((Commute.one_left (1-u)).sub_left hB)).symm

theorem normalizedCombination_positive {a b c X Y Z p : D}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hsum : a+b+c=1)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hZ : IsSelfAdjoint Z)
    (hax : Commute X a) (hay : Commute X b) (haz : Commute X c)
    (hbx : Commute Y a) (hby : Commute Y b) (hbz : Commute Y c)
    (hcx : Commute Z a) (hcy : Commute Z b) (hcz : Commute Z c)
    (hab : Commute b a) (hac : Commute c a) (hbc : Commute c b)
    (hpH : Commute p (a*X+b*Y+c*Z))
    (_hpa : Commute p a) (hpb : Commute p b) (hpc : Commute p c)
    (hx : a*(X*X-1)*star p=0) (hy : b*(Y*Y-1)*star p=0) (hz : c*(Z*Z-1)*star p=0)
    (hXY : 0≤p*(a*(X*Y+Y*X))*star p) (hXZ : 0≤p*(a*(X*Z+Z*X))*star p)
    (hYZ : 0≤p*(b*(Y*Z+Z*Y))*star p)
    (hZY : c*(Y*Z+Z*Y)=0) :
    let S := normalizeCutoff (a*X+b*Y+c*Z) (1/3)
    p*(S*S)=p ∧ 0≤p*(Y*S+S*Y)*star p ∧ 0≤p*(Z*S+S*Z)*star p := by
  let H := a*X+b*Y+c*Z
  have hH : IsSelfAdjoint H := by
    change star (a*X+b*Y+c*Z)=a*X+b*Y+c*Z
    rw [star_add,star_add,star_mul,star_mul,star_mul,ha.isSelfAdjoint.star_eq,hb.isSelfAdjoint.star_eq,hc.isSelfAdjoint.star_eq,
      hX.star_eq,hY.star_eq,hZ.star_eq,hax.eq,hby.eq,hcz.eq]
  have hXY' : 0≤p*((a*b)*(X*Y+Y*X))*star p := by
    have h := weighted_local_nonneg b (a*(X*Y+Y*X)) p hb
      (hab.mul_right ((hay.symm.mul_right hby.symm).add_right (hby.symm.mul_right hay.symm))) hpb.symm hXY
    simpa only [← mul_assoc,hab.eq] using h
  have hXZ' : 0≤p*((a*c)*(X*Z+Z*X))*star p := by
    have h := weighted_local_nonneg c (a*(X*Z+Z*X)) p hc
      (hac.mul_right ((haz.symm.mul_right hcz.symm).add_right (hcz.symm.mul_right haz.symm))) hpc.symm hXZ
    simpa only [← mul_assoc,hac.eq] using h
  have hYZ' : 0≤p*((b*c)*(Y*Z+Z*Y))*star p := by
    have he : (b*c)*(Y*Z+Z*Y)=0 := by rw [mul_assoc,hZY,mul_zero]
    rw [he,mul_zero,zero_mul]
  have hLower : (1/3 : ℝ) • (p*star p) ≤ p*(H*H)*star p :=
    three_weight_square_lower ha.isSelfAdjoint hb.isSelfAdjoint hc.isSelfAdjoint hsum hax hay haz hbx hby hbz hcx hcy hcz
      hab hac hbc hx hy hz hXY' hXZ' hYZ'
  have hYsq : 0≤p*(b*(Y*Y+Y*Y))*star p := by
    apply weighted_local_nonneg b _ _ hb ((hby.symm.mul_right hby.symm).add_right (hby.symm.mul_right hby.symm)) hpb.symm
    exact star_right_conjugate_nonneg (add_nonneg (by simpa only [hY.star_eq] using star_mul_self_nonneg Y)
      (by simpa only [hY.star_eq] using star_mul_self_nonneg Y)) p
  have hZsq : 0≤p*(c*(Z*Z+Z*Z))*star p := by
    apply weighted_local_nonneg c _ _ hc ((hcz.symm.mul_right hcz.symm).add_right (hcz.symm.mul_right hcz.symm)) hpc.symm
    exact star_right_conjugate_nonneg (add_nonneg (by simpa only [hZ.star_eq] using star_mul_self_nonneg Z)
      (by simpa only [hZ.star_eq] using star_mul_self_nonneg Z)) p
  have hHY : 0≤p*(H*Y+Y*H)*star p := by
    apply weighted_anticommutator_nonneg hbx.symm hby.symm hbz.symm hXY hYsq
    rw [add_comm (Z*Y),hZY,mul_zero,zero_mul]
  have hHZ : 0≤p*(H*Z+Z*H)*star p :=
    weighted_anticommutator_nonneg hcx.symm hcy.symm hcz.symm hXZ hYZ hZsq
  refine ⟨normalizeCutoff_sq_local hH (by norm_num) hpH hLower,?_,?_⟩
  · rw [add_comm]
    exact normalizeCutoff_anticommutator_nonneg hH hY (by norm_num) hpH hLower hHY
  · rw [add_comm]
    exact normalizeCutoff_anticommutator_nonneg hH hZ (by norm_num) hpH hLower hHZ

end Bost.KK.Associativity
