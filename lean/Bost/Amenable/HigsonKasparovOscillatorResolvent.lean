module

public import Bost.Amenable.HigsonKasparovUnboundedTransform

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov.BoundedTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem resolventFactors (F S : H →L[ℂ] H) (hcomm : Commute F S) (hunit : F*F+S*S=1) :
    (F-Complex.I • S)*(F+Complex.I • S)=1 ∧ (F+Complex.I • S)*(F-Complex.I • S)=1 := by
  have hI : Complex.I*Complex.I=-1 := by simpa only [pow_two] using Complex.I_sq
  have hss : (Complex.I • S)*(Complex.I • S)= -(S*S) := by
    rw [smul_mul_smul_comm,hI,neg_one_smul]
  have hfs : F*(Complex.I • S)=(Complex.I • S)*F := by
    rw [mul_smul_comm,smul_mul_assoc,hcomm.eq]
  constructor
  · rw [sub_mul,mul_add,mul_add,hfs,hss]
    calc
      _ = F*F+S*S := by abel
      _ = _ := hunit
  · rw [add_mul,mul_sub,mul_sub,hfs,hss]
    calc
      _ = F*F+S*S := by abel
      _ = _ := hunit

def resolventMinus (F S : H →L[ℂ] H) : H →L[ℂ] H := S*(F+Complex.I • S)

def resolventMinusDomain (F S : H →L[ℂ] H) (hS : Function.Injective S) (x : H) :
    (unbounded F S hS).domain := preimage F S hS ((F+Complex.I • S) x)

omit [CompleteSpace H] in
theorem resolventMinusDomain_coe (F S : H →L[ℂ] H) (hS : Function.Injective S) (x : H) :
    (resolventMinusDomain F S hS x : H)=resolventMinus F S x := rfl

omit [CompleteSpace H] in
theorem apply_resolventMinus (F S : H →L[ℂ] H) (hS : Function.Injective S) (hcomm : Commute F S)
    (hunit : F*F+S*S=1) (x : H) :
    unbounded F S hS (resolventMinusDomain F S hS x)-Complex.I • resolventMinus F S x=x := by
  rw [resolventMinusDomain,unbounded_preimage]
  have h := congrArg (fun T : H →L[ℂ] H => T x) (resolventFactors F S hcomm hunit).1
  simpa only [mul_apply_eq_comp,sub_apply,smul_apply,one_apply_eq_self,resolventMinus] using h

omit [CompleteSpace H] in
theorem resolventMinus_apply_domain (F S : H →L[ℂ] H) (hS : Function.Injective S)
    (hcomm : Commute F S) (hunit : F*F+S*S=1) (x : (unbounded F S hS).domain) :
    resolventMinus F S (unbounded F S hS x-Complex.I • (x:H))=(x:H) := by
  obtain ⟨y,hy⟩ := x.property
  have he : x=preimage F S hS y := Subtype.ext hy.symm
  rw [he,unbounded_preimage]
  change S ((F+Complex.I • S) ((F-Complex.I • S) y))=S y
  exact congrArg S (congrArg (fun T : H →L[ℂ] H => T y) (resolventFactors F S hcomm hunit).2)

theorem norm_resolventMinus_le (F S : H →L[ℂ] H) (hF : IsSelfAdjoint F) (hS : IsSelfAdjoint S)
    (hcomm : Commute F S) (hunit : F*F+S*S=1) : ‖resolventMinus F S‖≤‖S‖ := by
  have hstar : star (F+Complex.I • S)=F-Complex.I • S := by
    rw [star_add,star_smul,hF.star_eq,hS.star_eq]
    rw [show star Complex.I = -Complex.I from Complex.conj_I,neg_smul,sub_eq_add_neg]
  have hu : ‖F+Complex.I • S‖≤1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [pow_two,← CStarRing.norm_star_mul_self,hstar,(resolventFactors F S hcomm hunit).1,one_pow]
    exact ContinuousLinearMap.norm_id_le
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)

omit [CompleteSpace H] in
theorem resolventMinus_sub (F₁ S₁ F₂ S₂ : H →L[ℂ] H)
    (hS₁ : Function.Injective S₁) (hS₂ : Function.Injective S₂)
    (hc₁ : Commute F₁ S₁) (hc₂ : Commute F₂ S₂)
    (hu₁ : F₁*F₁+S₁*S₁=1) (hu₂ : F₂*F₂+S₂*S₂=1)
    (hdom : ∀ x : H, resolventMinus F₂ S₂ x ∈ (unbounded F₁ S₁ hS₁).domain)
    (J : H →L[ℂ] H)
    (hJ : ∀ x, unbounded F₂ S₂ hS₂ (resolventMinusDomain F₂ S₂ hS₂ x)-
      unbounded F₁ S₁ hS₁ ⟨resolventMinus F₂ S₂ x,hdom x⟩=J x) :
    resolventMinus F₁ S₁-resolventMinus F₂ S₂ = resolventMinus F₁ S₁*J := by
  apply ContinuousLinearMap.ext
  intro x
  let r₁ := resolventMinus F₁ S₁
  let r₂ := resolventMinus F₂ S₂
  let y₁ : (unbounded F₁ S₁ hS₁).domain := ⟨r₂ x,hdom x⟩
  let y₂ := resolventMinusDomain F₂ S₂ hS₂ x
  have h := apply_resolventMinus F₂ S₂ hS₂ hc₂ hu₂ x
  have he : unbounded F₁ S₁ hS₁ y₁-Complex.I • (y₁:H)=x-J x := by
    change unbounded F₂ S₂ hS₂ y₂-Complex.I • (r₂ x)=x at h
    have hj : unbounded F₂ S₂ hS₂ y₂-unbounded F₁ S₁ hS₁ y₁=J x := hJ x
    change unbounded F₁ S₁ hS₁ y₁-Complex.I • (r₂ x)=x-J x
    calc
      _ = (unbounded F₂ S₂ hS₂ y₂-Complex.I • r₂ x)-
          (unbounded F₂ S₂ hS₂ y₂-unbounded F₁ S₁ hS₁ y₁) := by abel
      _ = _ := congrArg₂ (· - ·) h hj
  have hh := resolventMinus_apply_domain F₁ S₁ hS₁ hc₁ hu₁ y₁
  rw [he,map_sub] at hh
  change r₁ x-r₂ x=r₁ (J x)
  change r₁ x-r₁ (J x)=r₂ x at hh
  rw [← hh]
  abel

end Bost.Amenable.HigsonKasparov.BoundedTransform
