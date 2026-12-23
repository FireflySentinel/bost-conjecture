module

public import Bost.KK.Associativity.SkandalisCombination
public import Bost.KK.Associativity.NormalizationCompatibility

@[expose] public noncomputable section


namespace Bost.KK.Associativity

open CStarAlgebra

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

def skandalisRaw (m u X Y Z : D) : D := (m*u)*X+(m*(1-u))*Y+(1-m)*Z

omit [PartialOrder D] [StarOrderedRing D] in
theorem skandalisRaw_sa {m u X Y Z : D}
    (hm : IsSelfAdjoint m) (hu : IsSelfAdjoint u) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hZ : IsSelfAdjoint Z)
    (hmu : Commute m u) (hmX : Commute m X) (huX : Commute u X)
    (hmY : Commute m Y) (huY : Commute u Y) (hmZ : Commute m Z) :
    IsSelfAdjoint (skandalisRaw m u X Y Z) := by
  have hA : IsSelfAdjoint (m*u) := by rw [IsSelfAdjoint,star_mul,hm.star_eq,hu.star_eq,hmu.symm.eq]
  have hB₀ : IsSelfAdjoint (1-u) := by rw [IsSelfAdjoint,star_sub,star_one,hu.star_eq]
  have hB₁ := (Commute.one_right m).sub_right hmu
  have hB : IsSelfAdjoint (m*(1-u)) := by rw [IsSelfAdjoint,star_mul,hm.star_eq,hB₀.star_eq,hB₁.symm.eq]
  have hC : IsSelfAdjoint (1-m) := by rw [IsSelfAdjoint,star_sub,star_one,hm.star_eq]
  have hAX : Commute X (m*u) := hmX.symm.mul_right huX.symm
  have hBY : Commute Y (m*(1-u)) := hmY.symm.mul_right ((Commute.one_right Y).sub_right huY.symm)
  have hCZ : Commute Z (1-m) := (Commute.one_right Z).sub_right hmZ.symm
  change star ((m*u)*X+(m*(1-u))*Y+(1-m)*Z)=_
  have h₁ : star ((m*u)*X)=(m*u)*X := by rw [star_mul,hA.star_eq,hX.star_eq,hAX.eq]
  have h₂ : star ((m*(1-u))*Y)=(m*(1-u))*Y := by rw [star_mul,hB.star_eq,hY.star_eq,hBY.eq]
  have h₃ : star ((1-m)*Z)=(1-m)*Z := by rw [star_mul,hC.star_eq,hZ.star_eq,hCZ.eq]
  rw [star_add,star_add,h₁,h₂,h₃]
  rfl

omit [PartialOrder D] [StarOrderedRing D] in
theorem skandalisRaw_commute {m u X Y Z p : D}
    (hm : Commute m p) (hu : Commute u p)
    (hX : (m*u)*(X*p-p*X)=0) (hY : (m*(1-u))*(Y*p-p*Y)=0) (hZ : (1-m)*(Z*p-p*Z)=0) :
    Commute p (skandalisRaw m u X Y Z) := by
  have ha : Commute p (m*u) := hm.symm.mul_right hu.symm
  have hb : Commute p (m*(1-u)) := hm.symm.mul_right ((Commute.one_right p).sub_right hu.symm)
  have hc : Commute p (1-m) := (Commute.one_right p).sub_right hm.symm
  change p*((m*u)*X+(m*(1-u))*Y+(1-m)*Z)=((m*u)*X+(m*(1-u))*Y+(1-m)*Z)*p
  apply sub_eq_zero.mp
  calc
    _ = (p*(m*u))*X+(p*(m*(1-u)))*Y+(p*(1-m))*Z-((m*u)*X+(m*(1-u))*Y+(1-m)*Z)*p := by noncomm_ring
    _ = -(m*u*(X*p-p*X)+m*(1-u)*(Y*p-p*Y)+(1-m)*(Z*p-p*Z)) := by
      rw [ha.eq,hb.eq,hc.eq]
      noncomm_ring
    _ = _ := by rw [hX,hY,hZ,add_zero,add_zero,neg_zero]

omit [PartialOrder D] [StarOrderedRing D] in
theorem skandalisRaw_odd {m u X Y Z Γ : D} (hm : Commute m Γ) (hu : Commute u Γ)
    (hX : Γ*X=-(X*Γ)) (hY : Γ*Y=-(Y*Γ)) (hZ : Γ*Z=-(Z*Γ)) :
    Γ*skandalisRaw m u X Y Z=-(skandalisRaw m u X Y Z*Γ) := by
  have ha : Commute Γ (m*u) := hm.symm.mul_right hu.symm
  have hb : Commute Γ (m*(1-u)) := hm.symm.mul_right ((Commute.one_right Γ).sub_right hu.symm)
  have hc : Commute Γ (1-m) := (Commute.one_right Γ).sub_right hm.symm
  change Γ*((m*u)*X+(m*(1-u))*Y+(1-m)*Z)=-(((m*u)*X+(m*(1-u))*Y+(1-m)*Z)*Γ)
  calc
    _ = (Γ*(m*u))*X+(Γ*(m*(1-u)))*Y+(Γ*(1-m))*Z := by noncomm_ring
    _ = (m*u)*(Γ*X)+(m*(1-u))*(Γ*Y)+(1-m)*(Γ*Z) := by rw [ha.eq,hb.eq,hc.eq]; noncomm_ring
    _ = _ := by rw [hX,hY,hZ]; noncomm_ring

omit [PartialOrder D] [StarOrderedRing D] in
theorem skandalisRaw_col {m u X Y Z t : D} (hmu : Commute m u)
    (hX : m*(X*t)=0) (hY : m*(Y*t)=0) (hZ : m*(Z*t)=0) :
    skandalisRaw m u X Y Z*t=Z*t := by
  have ha : (m*u)*(X*t)=0 := by rw [hmu.eq,mul_assoc,hX,mul_zero]
  have hb : (m*(1-u))*(Y*t)=0 := by
    rw [((Commute.one_right m).sub_right hmu).eq,mul_assoc,hY,mul_zero]
  calc
    _ = (m*u)*(X*t)+(m*(1-u))*(Y*t)+(1-m)*(Z*t) := by unfold skandalisRaw; noncomm_ring
    _ = _ := by rw [ha,hb,zero_add,zero_add,sub_mul,one_mul,hZ,sub_zero]

omit [PartialOrder D] [StarOrderedRing D] in
theorem skandalisRaw_local_delta {m u X Y Z X' Y' Z' p : D} (hmu : Commute m u)
    (hX : u*((X'-X)*p)=0) (hY : m*((Y'-Y)*p)=0) (hZ : (Z'-Z)*p=0) :
    (skandalisRaw m u X' Y' Z'-skandalisRaw m u X Y Z)*p=0 := by
  have ha : (m*u)*((X'-X)*p)=0 := by rw [mul_assoc,hX,mul_zero]
  have hb : (m*(1-u))*((Y'-Y)*p)=0 := by
    rw [((Commute.one_right m).sub_right hmu).eq,mul_assoc,hY,mul_zero]
  calc
    _ = (m*u)*((X'-X)*p)+(m*(1-u))*((Y'-Y)*p)+(1-m)*((Z'-Z)*p) := by unfold skandalisRaw; noncomm_ring
    _ = _ := by rw [ha,hb,hZ,mul_zero,add_zero,add_zero]

omit [PartialOrder D] [StarOrderedRing D] in
theorem corner_symm_odd {e S Γ : D} (he : e*e=e) (hΓ : Γ*Γ=1) (hEΓ : Commute e Γ)
    (hES : Commute e S) (hSΓ : Γ*S=-(S*Γ)) :
    (1/2 : ℝ) • (e*S*e-(e*Γ)*(e*S*e)*(e*Γ))=e*S := by
  have h₀ : e*S*e=e*S := by
    calc
      _ = e*(S*e) := by rw [mul_assoc]
      _ = e*(e*S) := by rw [← hES.eq]
      _ = _ := by rw [← mul_assoc,he]
  have h₁ : (e*Γ)*(e*S)*(e*Γ)=-(e*S) := by
    calc
      _ = e*(Γ*e)*S*e*Γ := by noncomm_ring
      _ = e*(e*Γ)*S*e*Γ := by rw [← hEΓ.eq]
      _ = (e*e)*(Γ*S)*e*Γ := by noncomm_ring
      _ = -(e*S)*(Γ*e)*Γ := by rw [he,hSΓ]; noncomm_ring
      _ = -(e*S)*(e*Γ)*Γ := by rw [← hEΓ.eq]
      _ = -(e*S*e)*(Γ*Γ) := by noncomm_ring
      _ = _ := by rw [h₀,hΓ,mul_one]
  rw [h₀,h₁,sub_neg_eq_add,← two_smul ℝ,smul_smul]
  norm_num

omit [PartialOrder D] [StarOrderedRing D] in
theorem corner_commute_local {e S p : D} (hpS : Commute p S)
    (hpe : p*e=p) (hep : e*p=p) : (e*S)*p-p*(e*S)=0 := by
  rw [mul_assoc,← hpS.eq,← mul_assoc,hep,← mul_assoc p e,hpe,hpS.eq,sub_self]

omit [PartialOrder D] [StarOrderedRing D] in
theorem corner_square_local {e S p : D} (he : e*e=e) (hES : Commute e S)
    (hpS : Commute p S) (hep : e*p=p) (hs : p*(S*S)=p) :
    ((e*S)*(e*S)-e)*p=0 := by
  have h : (e*S)*(e*S)=e*(S*S) := calc
    _ = e*(S*e)*S := by noncomm_ring
    _ = e*(e*S)*S := by rw [← hES.eq]
    _ = _ := by rw [← mul_assoc e e,he]; noncomm_ring
  rw [h,sub_mul,mul_assoc,← (hpS.mul_right hpS).eq,← mul_assoc,hep,hs,sub_self]

omit [PartialOrder D] [StarOrderedRing D] in
theorem corner_anticommutator_local {e S Y p : D} (hEY : Commute e Y) (hpe : p*e=p) :
    p*(Y*(e*S)+(e*S)*Y)*star p=p*(Y*S+S*Y)*star p := by
  calc
    _ = p*((Y*e)*S+e*(S*Y))*star p := by noncomm_ring
    _ = (p*e)*(Y*S+S*Y)*star p := by rw [← hEY.eq]; noncomm_ring
    _ = _ := by rw [hpe]



theorem half_add_self_real {R : Type*} [Ring R] [Algebra ℝ R] (x : R) : (1/2 : ℝ) • (x+x)=x := by
  rw [smul_add,← add_smul]
  norm_num

theorem half_symmetrized_selfAdjoint {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R] (x : R) :
    IsSelfAdjoint ((1/2 : ℝ) • (x+star x)) := by
  change star ((1/2 : ℝ) • (x+star x))=_
  rw [star_smul,star_trivial,star_add,star_star,add_comm]

theorem odd_part_selfAdjoint {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
    (Γ x : R) (hΓ : IsSelfAdjoint Γ) (hx : IsSelfAdjoint x) :
    IsSelfAdjoint ((1/2 : ℝ) • (x-Γ*x*Γ)) := by
  change star ((1/2 : ℝ) • (x-Γ*x*Γ))=_
  simp only [star_smul,star_trivial,star_sub,star_mul,hx.star_eq,hΓ.star_eq,mul_assoc]

theorem odd_part_odd {R : Type*} [Ring R] [Algebra ℝ R] (Γ x : R) (hΓ : Γ*Γ=1) :
    Γ*((1/2 : ℝ) • (x-Γ*x*Γ))=-(((1/2 : ℝ) • (x-Γ*x*Γ))*Γ) := by
  rw [mul_smul_comm,smul_mul_assoc,← smul_neg]
  congr 1
  calc
    _ = Γ*x-(Γ*Γ)*x*Γ := by noncomm_ring
    _ = Γ*x-x*Γ := by rw [hΓ,one_mul]
    _ = -(x*Γ-Γ*x*(Γ*Γ)) := by rw [hΓ,mul_one,neg_sub]
    _ = _ := by noncomm_ring

end Bost.KK.Associativity
