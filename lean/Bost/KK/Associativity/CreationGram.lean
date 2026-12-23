module

public import Bost.KK.Associativity.CreationApproximation
public import Bost.KK.Associativity.RightIdealSquare

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic CStarAlgebra

variable {D X : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

theorem rightIdeal_mem_of_gram_le (J : ClosedRightIdeal D) (t p : D)
    (hp : 0  ≤  p) (hpJ : p ∈ J.submodule) (h : t*star t  ≤  p) : t ∈ J.submodule := by
  let N := J.normalizer
  let I := J.normalizerIdeal
  let P : N := ⟨p,⟨J.normalizes_of_mem hpJ,by simpa only [hp.isSelfAdjoint.star_eq] using J.normalizes_of_mem hpJ⟩⟩
  have hP : P ∈ I.ideal := (J.mem_normalizerIdeal P).mpr
    ⟨hpJ,by change star p ∈ J.submodule; rwa [hp.isSelfAdjoint.star_eq]⟩
  let : PartialOrder N := CStarAlgebra.spectralOrder _
  let : StarOrderedRing N := CStarAlgebra.spectralOrderedRing _
  suffices h : t ∈ closure (J.submodule : Set D) by rwa [J.isClosed.closure_eq] at h
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨e,he,heS,he1,heSq⟩ := I.exists_ideal_contraction hP (mul_pos hε hε)
  refine ⟨e.val*t,J.mul_mem_right ((J.mem_normalizerIdeal e).mp he).1 t,?_⟩
  have heStar : star e.val=e.val := congrArg Subtype.val heS.star_eq
  let s := 1-e.val
  let z := s*t
  have hs : star s=s := by dsimp only [s]; rw [star_sub,star_one,heStar]
  have hId : z*star z=s*(t*star t)*s := by
    dsimp only [z]
    rw [star_mul,hs]
    noncomm_ring
  have hL : z*star z  ≤  s*p*s := by
    rw [hId]
    simpa only [hs] using star_left_conjugate_le_conjugate h s
  change ‖p*s‖ < ε*ε at heSq
  have hQ : ‖s*p*s‖ < ε*ε := by
    rw [mul_assoc]
    calc
      _  ≤  ‖s‖*‖p*s‖ := norm_mul_le _ _
      _  ≤  1*‖p*s‖ := mul_le_mul_of_nonneg_right he1 (norm_nonneg _)
      _ < ε*ε := by simpa only [one_mul] using heSq
  have hn : ‖z*star z‖ < ε*ε :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg hL (mul_star_self_nonneg z)).trans_lt hQ
  have hn' : ‖z‖*‖z‖ < ε*ε := by
    have hh := CStarRing.norm_star_mul_self (x := star z)
    rw [star_star,norm_star] at hh
    exact hh.symm ▸ hn
  have hz : ‖z‖ < ε := lt_of_not_ge (fun hh => (not_lt_of_ge (mul_self_le_mul_self hε.le hh)) hn')
  rw [dist_eq_norm]
  simpa only [z,s,sub_mul,one_mul] using hz

theorem creation_negPart_annihilated_gram (t Y W p : D)
    (hY : IsSelfAdjoint Y) (hW : IsSelfAdjoint W) (hInt : Y*t=t*W)
    (hp : 0 ≤ p) (hgram : star t*t  ≤  p) (hpos : 0 ≤ p*W*p) : t*W⁻=0 := by
  let J := creationRightIdeal (fun _ : Unit => p)
  have hT : star t ∈ J.submodule := rightIdeal_mem_of_gram_le J (star t) p hp
    (mem_creationRightIdeal (fun _ : Unit => p) ()) (by rwa [star_star])
  let r := CFC.sqrt (star t*t)
  have hr : IsSelfAdjoint r := (CFC.sqrt_nonneg (star t*t)).isSelfAdjoint
  have hrr : r*r=star t*t := CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg t)
  have hrJ : r ∈ J.submodule := mem_rightIdeal_of_mul_star_mem J r
    (by rw [hr.star_eq,hrr]; exact J.mul_mem_right hT t)
  have hpJ : ∀ z ∈ J.submodule, 0 ≤ star z*W*z := by
    have hspan : creationSpan (fun _ : Unit => p)  ≤  LinearMap.range (ContinuousLinearMap.mul ℂ D p).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,x⟩,rfl⟩
      exact ⟨x,rfl⟩
    have hclosed : IsClosed {z : D | 0 ≤ star z*W*z} :=
      isClosed_le continuous_const ((continuous_star.mul continuous_const).mul continuous_id)
    apply closure_minimal _ hclosed
    intro z hz
    obtain ⟨x,rfl⟩ := hspan hz
    change 0  ≤  star (p*x)*W*(p*x)
    rw [star_mul,hp.isSelfAdjoint.star_eq]
    have he : star x*p*W*(p*x)=star x*(p*W*p)*x := by noncomm_ring
    rw [he]
    exact star_left_conjugate_nonneg hpos x
  have hstar : star t*Y=W*star t := by
    simpa only [star_mul,hY.star_eq,hW.star_eq] using congrArg star hInt
  have hC : Commute W (star t*t) := by
    change W*(star t*t)=(star t*t)*W
    rw [← mul_assoc,← hstar,mul_assoc,hInt,← mul_assoc]
  have hR : Commute W r := by
    rw [show r=CFC.sqrt (star t*t) from rfl,CFC.sqrt_eq_real_sqrt _ (star_mul_self_nonneg t),
      cfcₙ_eq_cfc (hf0 := by simp)]
    exact (hC.symm.cfc_real _).symm
  have hRneg := negPart_annihilates_of_local_nonneg W r hW hR.symm
    (by rw [hr.star_eq]; simpa only [hr.star_eq] using hpJ r hrJ)
  have hN := sqrt_gram_norm t W⁻
  change ‖r*W⁻‖=‖t*W⁻‖ at hN
  rw [hRneg,norm_zero] at hN
  exact norm_eq_zero.mp hN.symm

theorem creation_weighted_positive_from_gram (T : X → D) (Y W m : D)
    (hY : IsSelfAdjoint Y) (hW : IsSelfAdjoint W) (hm : 0 ≤ m) (hm₁ : m ≤ 1) (hComm : Commute m Y)
    (hInt : ∀ i, m*(Y*T i-T i*W)=0)
    (p : X → D) (hp : ∀ i, 0 ≤ p i) (hgram : ∀ i, star (T i)*T i  ≤  p i)
    (hpos : ∀ i, 0 ≤ p i*W*p i)
    (z : D) (hz : z ∈ (creationRightIdeal T).submodule) : 0 ≤ star z*(m*Y)*z := by
  let r := CFC.sqrt m
  have hr : IsSelfAdjoint r := (CFC.sqrt_nonneg m).isSelfAdjoint
  have hrr : r*r=m := CFC.sqrt_mul_sqrt_self m hm
  have hR : Commute r Y := by
    rw [show r=CFC.sqrt m from rfl,CFC.sqrt_eq_real_sqrt _ hm,cfcₙ_eq_cfc (hf0 := by simp)]
    exact hComm.cfc_real _
  have hInt' (i : X) : Y*(r*T i)=(r*T i)*W := by
    have hs := sqrt_mul_of_mul_eq_zero m (Y*T i-T i*W) hm (hInt i)
    change r*(Y*T i-T i*W)=0 at hs
    rw [mul_sub,← mul_assoc,hR.eq,mul_assoc,← mul_assoc r] at hs
    exact sub_eq_zero.mp hs
  have hAnn (i : X) : (r*T i)*W⁻=0 := by
    apply creation_negPart_annihilated_gram _ Y W (p i) hY hW (hInt' i) (hp i) _ (hpos i)
    rw [star_mul,hr.star_eq,← mul_assoc, mul_assoc (star (T i)) r r,hrr,mul_assoc]
    rw [← mul_assoc]
    exact (star_left_conjugate_le_conjugate hm₁ (T i)).trans (by simpa only [mul_one] using hgram i)
  have h := creation_positive_on_ideal (fun i => r*T i) Y W hY hW hInt' hAnn
    (r*z) (creationRightIdeal_leftMul_mem T r hz)
  rw [star_mul,hr.star_eq] at h
  have he : star z*r*Y*(r*z)=star z*(m*Y)*z := calc
    _ = star z*(r*Y*r)*z := by noncomm_ring
    _ = _ := by rw [mul_assoc r Y,← hR.eq,← mul_assoc r r,hrr]
  exact he ▸ h

end Bost.KK.Associativity
