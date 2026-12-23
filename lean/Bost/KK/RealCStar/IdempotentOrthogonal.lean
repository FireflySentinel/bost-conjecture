module

public import Bost.KK.RealCStar.Foundation
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Algebra.Star.SelfAdjoint

@[expose] public noncomputable section

namespace Bost.KK.RealCStar

open Statement Topology
open scoped Ring

variable {A : Type*} [Ring A] [StarRing A]

def idempotentSymmetric (p : A) : A := p + star p - 1

theorem idempotentSymmetric_square (p : A) (hp : p*p=p) :
    idempotentSymmetric p * idempotentSymmetric p = 1 + star (p-star p) * (p-star p) := by
  have hps : star p * star p = star p := by
    rw [← star_mul,hp]
  simp only [idempotentSymmetric,star_sub,star_star]
  calc
    _ = (p*p-p) + (star p*star p-star p) + (1 + p*star p + star p*p - p - star p) := by
      noncomm_ring
    _ = _ := by
      rw [hp,hps,sub_self,sub_self,zero_add,zero_add]
      noncomm_ring
      rw [hp,hps]

theorem idempotentSymmetric_star (p : A) : star (idempotentSymmetric p) = idempotentSymmetric p := by
  simp only [idempotentSymmetric,star_sub,star_add,star_star,star_one]
  rw [add_comm (star p)]

theorem idempotentSymmetric_mul (p : A) (hp : p*p=p) :
    idempotentSymmetric p * p = star p * idempotentSymmetric p := by
  have hps : star p * star p = star p := by rw [← star_mul,hp]
  simp only [idempotentSymmetric,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,hp,hps]
  noncomm_ring

def orthogonalIdempotent (p : A) : A := p * (idempotentSymmetric p)⁻¹ʳ

theorem orthogonalIdempotent_star (p : A) (hp : p*p=p)
    (hu : IsUnit (idempotentSymmetric p)) : star (orthogonalIdempotent p) = orthogonalIdempotent p := by
  let d := idempotentSymmetric p
  have h : d*p=star p*d := idempotentSymmetric_mul p hp
  change star (p*d⁻¹ʳ) = p*d⁻¹ʳ
  rw [star_mul,← Ring.inverse_star,idempotentSymmetric_star]
  calc
    _ = (d⁻¹ʳ*star p)*(d*d⁻¹ʳ) := by rw [Ring.mul_inverse_cancel d hu,mul_one]
    _ = d⁻¹ʳ*(star p*d)*d⁻¹ʳ := by noncomm_ring
    _ = _ := by rw [← h,Ring.inverse_mul_cancel_left d p hu]

theorem orthogonalIdempotent_left (p : A) (hp : p*p=p) :
    p * orthogonalIdempotent p = orthogonalIdempotent p := by
  rw [orthogonalIdempotent,← mul_assoc,hp]

theorem orthogonalIdempotent_right (p : A) (hp : p*p=p)
    (hu : IsUnit (idempotentSymmetric p)) : orthogonalIdempotent p * p = p := by
  let q := orthogonalIdempotent p
  let d := idempotentSymmetric p
  have hqs := orthogonalIdempotent_star p hp hu
  have hqp' : q * star p = q := by
    have h := congrArg star (orthogonalIdempotent_left p hp)
    simpa only [star_mul,hqs] using h
  have hqd : q*d = p := Ring.inverse_mul_cancel_right d p hu
  change q*p=p
  calc
    q*p = q*d := by
      change q*p=q*(p+star p-1)
      rw [mul_sub,mul_add,mul_one,hqp',add_sub_cancel_right]
    _ = p := hqd

theorem orthogonalIdempotent_idem (p : A) (hp : p*p=p)
    (hu : IsUnit (idempotentSymmetric p)) :
    orthogonalIdempotent p * orthogonalIdempotent p = orthogonalIdempotent p := by
  calc
    _ = orthogonalIdempotent p * (p * orthogonalIdempotent p) := by rw [orthogonalIdempotent_left p hp]
    _ = _ := by rw [← mul_assoc,orthogonalIdempotent_right p hp hu,orthogonalIdempotent_left p hp]

theorem orthogonalIdempotent_eq_self (p : A) (hp : p*p=p) (hs : star p = p)
    (hu : IsUnit (idempotentSymmetric p)) : orthogonalIdempotent p = p := by
  have h := congrArg star (orthogonalIdempotent_right p hp hu)
  rw [star_mul,orthogonalIdempotent_star p hp hu,hs,orthogonalIdempotent_left p hp] at h
  exact h

theorem map_orthogonalIdempotent {B : Type*} [Ring B] [StarRing B] (f : A →+* B) (hf : ∀ a, f (star a) = star (f a))
    (p : A) (hu : IsUnit (idempotentSymmetric p)) :
    f (orthogonalIdempotent p) = orthogonalIdempotent (f p) := by
  rw [orthogonalIdempotent,orthogonalIdempotent,map_mul,hu.map_ringInverse f]
  congr 1
  simp only [idempotentSymmetric,map_sub,map_add,hf,map_one]

section Normed

variable {𝕜 : Type} {A : Type*} [RCLike 𝕜] [NormedRing A] [StarRing A] [CStarRing A]
  [NormedSpace 𝕜 A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]

omit [CStarRing A] [StarModule 𝕜 A] [CompleteSpace A] in
theorem isUnit_one_add_star_mul_self_of_isCStar (hA : IsCStar 𝕜 A) (b : A) :
    IsUnit (1 + star b*b) := by
  obtain ⟨d,h₁,h₂⟩ := isCStar_iff_quasi.mp hA b
  exact ⟨⟨1+star b*b,1+d,by
    calc
      _ = 1 + (d+star b*b+star b*b*d) := by noncomm_ring
      _ = 1 := by rw [h₁,add_zero],by
    calc
      _ = 1 + (star b*b+d+d*(star b*b)) := by noncomm_ring
      _ = 1 := by rw [h₂,add_zero]⟩,rfl⟩

omit [CStarRing A] [StarModule 𝕜 A] [CompleteSpace A] in
theorem isUnit_idempotentSymmetric (hA : IsCStar 𝕜 A) (p : A) (hp : p*p=p) :
    IsUnit (idempotentSymmetric p) := by
  apply (isUnit_pow_iff (n := 2) (by decide)).mp
  rw [pow_two,idempotentSymmetric_square p hp]
  exact isUnit_one_add_star_mul_self_of_isCStar hA (p-star p)

omit [StarModule 𝕜 A] in
theorem continuous_orthogonalIdempotent (hA : IsCStar 𝕜 A) {X : Type*}
    [TopologicalSpace X] {p : X → A} (hp : Continuous p) (hi : ∀ x, p x*p x=p x) :
    Continuous (fun x => orthogonalIdempotent (p x)) := by
  apply hp.mul
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : Continuous (fun y => idempotentSymmetric (p y)) :=
    (hp.add hp.star).sub continuous_const
  have hu := isUnit_idempotentSymmetric hA (p x) (hi x)
  have hinv : ContinuousAt Ring.inverse (idempotentSymmetric (p x)) := by
    simpa only [hu.unit_spec] using NormedRing.inverse_continuousAt hu.unit
  exact ContinuousAt.comp (f := fun y => idempotentSymmetric (p y)) (x := x) hinv hc.continuousAt

end Normed

end Bost.KK.RealCStar
