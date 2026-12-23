module

public import Bost.Analytic.KasparovProductCalkin
public import Bost.KK.RealCStar.Adjointable
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public noncomputable section

namespace Bost.KK.Existence

open Bost.Analytic
open scoped CStarAlgebra

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

theorem bridgeProduct_positive {m n P Q F a : D} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hF : IsSelfAdjoint F) (hmF : Commute m F) (hnF : Commute n F)
    (hmP : Commute m P) (hnQ : Commute n Q) (hmA : Commute m a)
    (hnD : n*(F-Q)=0) (hPos : 0 ≤ a*(P*F+F*P)*star a) :
    0 ≤ a*(kasparovProductOperator m n P Q*F+F*kasparovProductOperator m n P Q)*star a := by
  let r := CFC.sqrt m
  let s := CFC.sqrt n
  have hr : 0 ≤ r := CFC.sqrt_nonneg _
  have hs : 0 ≤ s := CFC.sqrt_nonneg _
  have hcomm {x y : D} (hx : 0 ≤ x) (hxy : Commute x y) : Commute (CFC.sqrt x) y := by
    rw [CFC.sqrt_eq_real_sqrt _ hx,cfcₙ_eq_cfc (hf0 := by simp)]
    exact hxy.cfc_real _
  have hrF := hcomm hm hmF
  have hsF := hcomm hn hnF
  have hrP := hcomm hm hmP
  have hrA := hcomm hm hmA
  have hsQ := hcomm hn hnQ
  have hDelta : s*(F-Q)=0 := sqrt_mul_eq_zero_of_mul_eq_zero hn hnD
  have hFQ : s*F=s*Q := by rw [mul_sub] at hDelta; exact sub_eq_zero.mp hDelta
  have hExpand : kasparovProductOperator m n P Q*F+F*kasparovProductOperator m n P Q =
      r*(P*F+F*P)+(s*F*F+s*F*F) := by
    change (r*P+s*Q)*F+F*(r*P+s*Q)=_
    calc _ = (r*P)*F+(s*Q)*F+(F*r)*P+(F*s)*Q := by noncomm_ring
      _ = (r*P)*F+(s*F)*F+(r*F)*P+(s*F)*Q := by rw [hrF.eq.symm,hsF.eq.symm,← hFQ]
      _ = (r*P)*F+(s*F)*F+(r*F)*P+(s*F)*F := by
        have he : (s*F)*Q=(s*F)*F := by
          calc _ = F*(s*Q) := by rw [hsF.eq,mul_assoc]
            _ = F*(s*F) := congrArg (F*·) hFQ.symm
            _ = _ := by rw [← mul_assoc,hsF.eq]
        rw [he]
      _ = _ := by noncomm_ring
  have hRP : Commute r (a*(P*F+F*P)*star a) := by
    have ha' : Commute r (star a) := by
      have h := congrArg star hrA.eq
      rw [star_mul,star_mul,hr.isSelfAdjoint.star_eq] at h
      exact h.symm
    exact ((hrA.mul_right ((hrP.mul_right hrF).add_right (hrF.mul_right hrP))).mul_right ha')
  have hP' : 0 ≤ r*(a*(P*F+F*P)*star a) := hRP.mul_nonneg hr hPos
  have hSF : 0 ≤ s*F*F := by
    rw [mul_assoc]
    exact (hsF.mul_right hsF).mul_nonneg hs (by simpa only [hF.star_eq] using star_mul_self_nonneg F)
  rw [hExpand,mul_add,add_mul,← mul_assoc a r,hrA.eq.symm,mul_assoc r]
  rw [mul_assoc r (a*(P*F+F*P)) (star a)]
  exact add_nonneg hP' (star_right_conjugate_nonneg (add_nonneg hSF hSF) a)

theorem map_half_symm {R S : Type*} [Ring R] [Ring S] [StarRing R] [StarRing S]
    [Algebra ℝ R] [Algebra ℝ S] (f : R →⋆ₐ[ℝ] S) (T k : R)
    (hT : star T=T) (hk : f k=0) : f ((1/2 : ℝ) • (T+k+star (T+k)))=f T := by
  have hF : star (f T)=f T := (map_star f T).symm.trans (congrArg f hT)
  rw [map_smul,map_add,map_star,map_add,hk,add_zero,hF,smul_add,← add_smul]
  norm_num

section HilbertModule

open Bost.KK.RealCStar Bost.Statement

variable {𝕜 : Type} [RCLike 𝕜] {C : Type*}
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  (H : HilbertModule 𝕜 C)

local notation "Adj" => H.adjointable

local instance bridgeInnerDReal : NormedAlgebra ℝ Adj := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance bridgeInnerDStar : StarModule ℝ Adj where
  star_smul r S := by
    change star ((r:𝕜) • S)=(r:𝕜) • star S
    rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

theorem bridgeSymmPositiveOfInner (T : Adj) (h : ∀ x : (H).V, IsPos ((H).inner x (T.val x))) :
    IsPos ((1/2 : ℝ) • (T+star T)) := by
  let S : Adj := (1/2 : ℝ) • (T+star T)
  have hs : IsSelfAdjoint S := by rw [IsSelfAdjoint,show S = (1/2 : ℝ) • (T+star T) from rfl,
    star_smul,star_trivial,star_add,star_star,add_comm]
  apply (adjointable_isPos_iff_inner H S hs).2
  intro x
  have hk := h x
  have hk' : star ((H).inner x (T.val x)) = (H).inner x (T.val x) := by
    obtain ⟨u,hu⟩ := hk
    rw [hu,star_mul,star_star]
  have hstar := (H).isAdjoint_star T x x
  rw [← (H).inner_star] at hstar
  have he : (H).inner x (S.val x) = (H).inner x (T.val x) := by
    change (H).inner x (((1/2 : ℝ) : 𝕜) • (T.val x+(star T).val x)) = _
    rw [(H).inner_smul,(H).inner_add,← hstar,hk', ← two_smul 𝕜,smul_smul]
    have hscalar : ((1/2 : ℝ) : 𝕜)*2=1 := calc
      _ = ((1/2*2 : ℝ) : 𝕜) := by rw [RCLike.ofReal_mul,RCLike.ofReal_ofNat]
      _ = 1 := by norm_num
    rw [hscalar,one_smul]
  rwa [he]

end HilbertModule

end Bost.KK.Existence
