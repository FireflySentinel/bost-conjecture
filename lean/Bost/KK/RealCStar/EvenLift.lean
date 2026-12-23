module

public import Bost.KK.RealCStar.Quotient
public import Bost.KK.RealCStar.Positive
public import Mathlib.Tactic.NoncommRing

@[expose] public noncomputable section

namespace Bost.KK.RealCStar

variable {P : Type*} [NormedRing P] [NormedAlgebra ℝ P] [StarRing P] [StarModule ℝ P]
  [CStarRing P] [CompleteSpace P] [Nontrivial P] [NormOneClass P]
  [Fact (∀ s : P, ∀ r : ℝ, 0<r → IsUnit (algebraMap ℝ P r+star s*s))]
  (J : ClosedStarIdeal P)

local notation "q" => J.quotientStarHom


omit [NormOneClass P] in
theorem exists_evenLift_of_positive (f g Γ : P) (hfs : star f=f) (hgs : star g=g)
    (hΓs : star Γ=Γ) (hΓsq : Γ*Γ=1) (hΓn : ‖Γ‖≤1)
    (hfa : Γ*f=-(f*Γ)) (hga : Γ*g=-(g*Γ)) (hfq : q f*q f=1) (hgq : q g*q g=1)
    (hanti : Pos (q (f*g+g*f))) :
    ∃ b : P, IsSelfAdjoint b ∧ Commute Γ b ∧ ‖b‖<3 ∧ b-(f-g)^2 ∈ J.ideal := by
  let d := (f-g)^2
  have hds : star d=d := by simp [d,star_pow,star_sub,hfs,hgs]
  have hdiff : Γ*(f-g) = -((f-g)*Γ) := by rw [mul_sub,sub_mul,hfa,hga]; abel
  have hdc : Commute Γ d := by
    show Γ*d=d*Γ
    dsimp [d]
    rw [pow_two,← mul_assoc,hdiff,neg_mul,mul_assoc,hdiff,mul_neg,neg_neg,←mul_assoc]
  have hn : ‖q d‖ ≤ 2 := by
    rcases subsingleton_or_nontrivial J.Quotient with htr | hntr
    · have hz : q d=0 := Subsingleton.elim _ _
      rw [hz,norm_zero]; norm_num
    · let : Nontrivial J.Quotient := hntr
      let : Fact (∀ s : J.Quotient, ∀ a : ℝ, 0<a → IsUnit (algebraMap ℝ J.Quotient a+star s*s)) :=
        ⟨J.quotientUnitPositive⟩
      have hSpec : SpecReal J.Quotient := ClosedStarIdeal.specReal
      have hp : Pos (q d) := by
        have he : q d = star (q (f-g))*q (f-g) := by rw [← map_star,← map_mul,star_sub,hfs,hgs,←pow_two]
        rw [he]
        exact pos_of_isUnit (IsSelfAdjoint.star_mul_self _) (fun r hr => J.quotientUnitPositive _ r hr)
      have he : (2 : J.Quotient)-q d=q (f*g+g*f) := by
        dsimp [d]
        rw [pow_two,map_mul,map_sub,map_add,map_mul,map_mul,sub_mul,mul_sub,mul_sub,hfq,hgq]
        rw [show (2 : J.Quotient) = (2 : ℤ) • (1 : J.Quotient) by norm_num]
        abel
      have hs := hp.norm_le hSpec (he.symm ▸ hanti)
      have h2 : ‖(2 : J.Quotient)‖≤2 := by
        rw [show (2 : J.Quotient)=1+1 from by norm_num]
        exact (norm_add_le _ _).trans (by rw [norm_one]; norm_num)
      exact hs.trans h2
  obtain ⟨b₀,hb₀,hb₀n⟩ := J.quotient_norm_lt_rep (q d) (show 0 < (1:ℝ) by norm_num)
  change q b₀=q d at hb₀
  let b₁ := (1/2 : ℝ) • (b₀+star b₀)
  have hb₁s : star b₁=b₁ := by simp [b₁,star_smul,star_trivial,add_comm]
  have hb₁q : q b₁=q d := by
    dsimp [b₁]
    rw [map_smul,map_add,map_star,hb₀,←map_star,hds,←two_smul ℝ,smul_smul]
    norm_num
  have hb₁n : ‖b₁‖<3 := by
    calc ‖b₁‖ ≤ ‖(1/2:ℝ)‖ * ‖b₀+star b₀‖ := norm_smul_le _ _
      _ ≤ (1/2) * (‖b₀‖+‖star b₀‖) := by rw [Real.norm_of_nonneg (by norm_num)]; gcongr; exact norm_add_le _ _
      _ < 3 := by rw [norm_star]; linarith
  let b := (1/2 : ℝ) • (b₁+Γ*b₁*Γ)
  have hbs : IsSelfAdjoint b := by
    rw [IsSelfAdjoint,show b = (1/2:ℝ) • (b₁+Γ*b₁*Γ) from rfl,star_smul,star_trivial,star_add,star_mul,star_mul,
      hΓs,hb₁s,mul_assoc]
  have hbc : Commute Γ b := by
    show Γ*b=b*Γ
    dsimp [b]
    rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,←mul_assoc, ← mul_assoc Γ Γ b₁,
      hΓsq,one_mul,mul_assoc (Γ*b₁) Γ Γ,hΓsq,mul_one,add_comm]
  have hbq : q b=q d := by
    dsimp [b]
    have he : Γ*d*Γ=d := by rw [hdc.eq,mul_assoc,hΓsq,mul_one]
    rw [map_smul,map_add,map_mul,map_mul,hb₁q,←map_mul,←map_mul,he,←two_smul ℝ,smul_smul]
    norm_num
  have hbn : ‖b‖<3 := by
    have he : ‖Γ*b₁*Γ‖ ≤ ‖b₁‖ := calc
      _ ≤ ‖Γ‖*‖b₁‖*‖Γ‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1*‖b₁‖*1 := by gcongr
      _ = _ := by ring
    calc ‖b‖ ≤ ‖(1/2:ℝ)‖*‖b₁+Γ*b₁*Γ‖ := norm_smul_le _ _
      _ ≤ (1/2)*(‖b₁‖+‖Γ*b₁*Γ‖) := by rw [Real.norm_of_nonneg (by norm_num)]; gcongr; exact norm_add_le _ _
      _ < 3 := by linarith
  refine ⟨b,hbs,hbc,hbn,(ClosedStarIdeal.quotientStarHom_eq_zero J).1 ?_⟩
  change q (b-d)=0
  rw [map_sub,hbq,sub_self]

omit [StarModule ℝ P] [CStarRing P] [CompleteSpace P] in
omit [Nontrivial P] [NormOneClass P] [Fact (∀ (s : P) (r : ℝ), 0 < r → IsUnit ((algebraMap ℝ P) r + star s * s))] in
theorem sq_sub_one_mem (a : P) (h : q a*q a=1) : a*a-1 ∈ J.ideal :=
  (ClosedStarIdeal.quotientStarHom_eq_zero J).1 <| (map_sub q (a*a) 1).trans <| by
    rw [map_mul,map_one,h,sub_self]

omit [StarModule ℝ P] [CStarRing P] [CompleteSpace P] in
omit [Nontrivial P] [NormOneClass P] [Fact (∀ (s : P) (r : ℝ), 0 < r → IsUnit ((algebraMap ℝ P) r + star s * s))] in
theorem quotient_pow_sub (b f g : P) (h : b-(f-g)^2 ∈ J.ideal) : q b=(q f-q g)^2 := by
  have he := (ClosedStarIdeal.quotientStarHom_eq_zero J).2 h
  rw [map_sub,map_pow,map_sub,sub_eq_zero] at he
  exact he

omit [StarModule ℝ P] [CStarRing P] [CompleteSpace P] [Nontrivial P] [NormOneClass P] [Fact (∀ (s : P) (r : ℝ), 0 < r → IsUnit ((algebraMap ℝ P) r + star s * s))] [NormedAlgebra ℝ P] in
theorem selfAdjoint_anticommutator {f g : P} (hf : IsSelfAdjoint f) (hg : IsSelfAdjoint g) :
    IsSelfAdjoint (f*g+g*f) := by
  rw [IsSelfAdjoint,star_add,star_mul,star_mul,hf.star_eq,hg.star_eq,add_comm]

end Bost.KK.RealCStar
