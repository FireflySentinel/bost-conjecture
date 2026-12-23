module

public import Bost.Amenable.Asymptotic.EndpointAnnihilator

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ComplexOrder

namespace Bost.Asymptotic

variable {D : Type*} [CStarAlgebra D]

structure ProjectionPair (w p q : D) : Prop where
  selfAdjoint : IsSelfAdjoint w
  commute_first : Commute w p
  commute_second : Commute w q
  square_first : (1 - w) * (p * p - p) = 0
  adjoint_first : (1 - w) * (star p - p) = 0
  square_second : w * (q * q - q) = 0
  adjoint_second : w * (star q - q) = 0
  commutator : w * (p * q - q * p) = 0

namespace ProjectionPair

variable {w p q : D} (h : ProjectionPair w p q)
include h

theorem isStarNormal : IsStarNormal w := h.selfAdjoint.isStarNormal

theorem commute_product (f : ℂ → ℂ) : Commute (cfc f w) (p * q) :=
  (h.commute_first.mul_right h.commute_second).cfc
    (by rw [h.selfAdjoint.star_eq]; exact h.commute_first.mul_right h.commute_second) f

theorem commute_weight : Commute (w * (1 - w)) p ∧ Commute (w * (1 - w)) q :=
  ⟨h.commute_first.mul_left ((Commute.one_left p).sub_left h.commute_first),
    h.commute_second.mul_left ((Commute.one_left q).sub_left h.commute_second)⟩

omit h in
theorem weight_first (x : D) (hx : (1 - w) * x = 0) : w * (1 - w) * x = 0 := by
  rw [mul_assoc, hx, mul_zero]

omit h in
theorem weight_second (x : D) (hx : w * x = 0) : w * (1 - w) * x = 0 := by
  rw [show w * (1 - w) = (1 - w) * w by rw [mul_sub, sub_mul, mul_one, one_mul], mul_assoc, hx,
    mul_zero]

theorem weight_product_square : w * (1 - w) * (p * q * (p * q) - p * q) = 0 := by
  obtain ⟨hp, hq⟩ := h.commute_weight
  set e := w * (1 - w) with he
  have hpp : e * (p * p) = e * p := by
    have h1 := weight_first _ h.square_first
    rwa [← he, mul_sub, sub_eq_zero] at h1
  have hqq : e * (q * q) = e * q := by
    have h1 := weight_second _ h.square_second
    rwa [← he, mul_sub, sub_eq_zero] at h1
  have hqp : e * (q * p) = e * (p * q) := by
    have h1 := weight_second _ h.commutator
    rw [← he, mul_sub, sub_eq_zero] at h1
    exact h1.symm
  have key : e * (p * q * (p * q)) = e * (p * q) :=
    calc e * (p * q * (p * q)) = p * (e * (q * p)) * q := by
          simp only [← mul_assoc]
          rw [hp.eq]
      _ = p * (e * (p * q)) * q := by rw [hqp]
      _ = e * (p * p) * (q * q) := by
          simp only [← mul_assoc]
          rw [← hp.eq]
      _ = p * (e * (q * q)) := by
          rw [hpp, hp.eq]
          simp only [mul_assoc]
      _ = e * (p * q) := by
          rw [hqq, ← mul_assoc, ← hp.eq, mul_assoc]
  rw [mul_sub, key, sub_self]

theorem weight_product_star : w * (1 - w) * (star (p * q) - p * q) = 0 := by
  obtain ⟨hp, hq⟩ := h.commute_weight
  set e := w * (1 - w) with he
  have hps : e * star p = e * p := by
    have h1 := weight_first _ h.adjoint_first
    rwa [← he, mul_sub, sub_eq_zero] at h1
  have hqs : e * star q = e * q := by
    have h1 := weight_second _ h.adjoint_second
    rwa [← he, mul_sub, sub_eq_zero] at h1
  have hqp : e * (q * p) = e * (p * q) := by
    have h1 := weight_second _ h.commutator
    rw [← he, mul_sub, sub_eq_zero] at h1
    exact h1.symm
  have key : e * (star q * star p) = e * (p * q) := by
    rw [← mul_assoc, hqs, hq.eq, mul_assoc, hps, ← mul_assoc, ← hq.eq, mul_assoc, hqp]
  rw [star_mul, mul_sub, key, sub_self]

theorem annihilate (hw : ∀ z ∈ spectrum ℂ w, z * (1 - z) = 0 → z = 0 ∨ z = 1) (x : D)
    (hx : w * (1 - w) * x = 0) (f : ℂ → ℂ) (hf : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    cfc f w * x = 0 := by
  have := h.isStarNormal
  refine cfc_mul_eq_zero_of_endpoints w x hx f hf fun z hz he => ?_
  rcases hw z hz he with rfl | rfl
  · exact h0
  · exact h1

theorem cfc_mul_product (f g : ℂ → ℂ) (hf : Continuous f) (hg : Continuous g) (hf0 : f 0 = 0)
    (hf1 : f 1 = 0) :
    cfc f w * (p * q) * (cfc g w * (p * q)) = cfc (fun z => f z * g z) w * (p * q) := by
  have := h.isStarNormal
  have hw : ∀ z ∈ spectrum ℂ w, z * (1 - z) = 0 → z = 0 ∨ z = 1 := fun z _ he =>
    (mul_eq_zero.mp he).imp_right fun h => (sub_eq_zero.mp h).symm
  have e : cfc f w * (p * q) * (cfc g w * (p * q)) =
      cfc (fun z => f z * g z) w * (p * q * (p * q)) := by
    rw [cfc_mul f g w hf.continuousOn hg.continuousOn, mul_assoc, ← mul_assoc (p * q),
      ← (h.commute_product g).eq]
    simp only [mul_assoc]
  rw [e, ← sub_eq_zero, ← mul_sub]
  exact h.annihilate hw _ h.weight_product_square _ (hf.mul hg)
    (by rw [hf0, zero_mul]) (by rw [hf1, zero_mul])

theorem star_cfc_product (f : ℂ → ℂ) (hf : Continuous f) (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    star (cfc f w * (p * q)) = cfc (fun z => star (f z)) w * (p * q) := by
  have := h.isStarNormal
  have hw : ∀ z ∈ spectrum ℂ w, z * (1 - z) = 0 → z = 0 ∨ z = 1 := fun z _ he =>
    (mul_eq_zero.mp he).imp_right fun h => (sub_eq_zero.mp h).symm
  have hc : Commute (cfc (fun z => star (f z)) w) (star (p * q)) := by
    have h1 := (h.commute_product f).star_star
    rwa [← cfc_star f w] at h1
  rw [star_mul, ← cfc_star f w, ← hc.eq, ← sub_eq_zero, ← mul_sub]
  exact h.annihilate hw _ h.weight_product_star _ hf.star
    (by rw [hf0, star_zero]) (by rw [hf1, star_zero])

theorem cfc_mul_invariant (p' q' : D) (hp : (1 - w) * (p' - p) = 0) (hq : w * (q' - q) = 0)
    (f : ℂ → ℂ) (hf : Continuous f) (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    cfc f w * (p' * q') = cfc f w * (p * q) := by
  have hw : ∀ z ∈ spectrum ℂ w, z * (1 - z) = 0 → z = 0 ∨ z = 1 := fun z _ he =>
    (mul_eq_zero.mp he).imp_right fun h => (sub_eq_zero.mp h).symm
  have key : w * (1 - w) * (p' * q' - p * q) = 0 := by
    have e : p' * q' - p * q = (p' - p) * q' + p * (q' - q) := by
      rw [sub_mul, mul_sub]
      abel
    rw [e, mul_add, ← mul_assoc, weight_first _ hp, zero_mul, zero_add, ← mul_assoc,
      h.commute_weight.1.eq, mul_assoc, weight_second _ hq, mul_zero]
  rw [← sub_eq_zero, ← mul_sub]
  exact h.annihilate hw _ key f hf hf0 hf1

end ProjectionPair

end Bost.Asymptotic
