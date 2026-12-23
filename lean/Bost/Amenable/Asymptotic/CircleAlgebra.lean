module

public import Bost.Analytic.ClosedStarIdealQuotient
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

@[expose] public section

noncomputable section
open Set Filter Topology OAI.Pureness

namespace Bost.Asymptotic

variable {A : Type*} [CStarAlgebra A]

def circleRoot (r : A) : A := cfc (fun t : ℝ => Real.sqrt (t * (1 - t))) r

theorem continuous_circleProfileRoot : Continuous fun t : ℝ => Real.sqrt (t * (1 - t)) := by
  fun_prop

theorem star_circleRoot (r : A) : star (circleRoot r) = circleRoot r :=
  IsSelfAdjoint.cfc.star_eq

theorem circleRoot_mul_self {r : A} (hr : IsSelfAdjoint r) (hs : spectrum ℝ r ⊆ Icc 0 1) :
    circleRoot r * circleRoot r = r * (1 - r) := by
  have h1 : cfc (fun t : ℝ => 1 - t) r = 1 - r := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t) r, cfc_const_one ℝ r hr,
      cfc_id' ℝ r hr]
  have h2 : cfc (fun t : ℝ => t * (1 - t)) r = r * (1 - r) := by
    rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => 1 - t) r, cfc_id' ℝ r hr, h1]
  rw [circleRoot, ← cfc_mul _ _ r continuous_circleProfileRoot.continuousOn
    continuous_circleProfileRoot.continuousOn, ← h2]
  refine cfc_congr fun t ht => ?_
  have h := hs ht
  exact Real.mul_self_sqrt (mul_nonneg h.1 (sub_nonneg.mpr h.2))

theorem circleRoot_map (τ : A →⋆ₐ[ℂ] A) (hτ : Continuous τ) {r : A} (hr : IsSelfAdjoint r) :
    τ (circleRoot r) = circleRoot (τ r) :=
  τ.map_cfc _ r (hf := continuous_circleProfileRoot.continuousOn) (hφ := hτ) (ha := hr)
    (hφa := hr.map τ)

theorem continuous_circleRoot {X : Type*} [TopologicalSpace X] {r : X → A} (hc : Continuous r)
    (hr : ∀ x, IsSelfAdjoint (r x)) (hs : ∀ x, spectrum ℝ (r x) ⊆ Icc 0 1) :
    Continuous fun x => circleRoot (r x) :=
  Continuous.cfc' isCompact_Icc _ hc hs continuous_circleProfileRoot.continuousOn hr

variable [PartialOrder A] [StarOrderedRing A]

local instance (J : ClosedStarIdeal A) :
    ContinuousFunctionalCalculus ℝ J.Quotient IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

structure CircleData (J : ClosedStarIdeal A) (r W : A) : Prop where
  selfAdjoint : IsSelfAdjoint r
  spectrum : spectrum ℝ r ⊆ Icc 0 1
  commute : r * W - W * r ∈ J.ideal
  isometry : r * (1 - r) * (star W * W - 1) ∈ J.ideal
  coisometry : r * (1 - r) * (W * star W - 1) ∈ J.ideal

namespace CircleData

variable {J : ClosedStarIdeal A} {r W : A} (h : CircleData J r W)

include h

omit [PartialOrder A] [StarOrderedRing A] in
theorem quotient_commute : Commute (J.quotientStarHom r) (J.quotientStarHom W) := by
  have hc := (J.quotientStarHom_eq_zero).mpr h.commute
  rwa [map_sub, map_mul, map_mul, sub_eq_zero] at hc

omit [PartialOrder A] [StarOrderedRing A] in
theorem quotient_commute_star :
    Commute (J.quotientStarHom r) (J.quotientStarHom (star W)) := by
  have hs : star (J.quotientStarHom r) = J.quotientStarHom r :=
    (h.selfAdjoint.map J.quotientStarHom).star_eq
  have hc := h.quotient_commute.star_star
  rwa [hs, ← map_star] at hc

theorem quotient_root :
    J.quotientStarHom (circleRoot r) =
      cfc (fun t : ℝ => Real.sqrt (t * (1 - t))) (J.quotientStarHom r) :=
  J.quotientStarHom.map_cfc _ r (hf := continuous_circleProfileRoot.continuousOn)
    (hφ := J.quotientStarHom_continuous) (ha := h.selfAdjoint)
    (hφa := h.selfAdjoint.map J.quotientStarHom)

theorem root_commute : Commute (J.quotientStarHom (circleRoot r)) (J.quotientStarHom W) := by
  rw [h.quotient_root]
  exact h.quotient_commute.cfc_real _

theorem root_commute_star :
    Commute (J.quotientStarHom (circleRoot r)) (J.quotientStarHom (star W)) := by
  rw [h.quotient_root]
  exact h.quotient_commute_star.cfc_real _

theorem root_commute_radius :
    Commute (J.quotientStarHom (circleRoot r)) (J.quotientStarHom r) := by
  rw [h.quotient_root]
  exact (Commute.refl _).cfc_real _

omit [PartialOrder A] [StarOrderedRing A] in
theorem root_sq :
    J.quotientStarHom (circleRoot r) * J.quotientStarHom (circleRoot r) =
      J.quotientStarHom r * (1 - J.quotientStarHom r) := by
  rw [← map_mul, circleRoot_mul_self h.selfAdjoint h.spectrum, map_mul, map_sub, map_one]

theorem root_mul_eq_zero {k : A} (hk : r * (1 - r) * k ∈ J.ideal) :
    J.quotientStarHom (circleRoot r) * J.quotientStarHom k = 0 := by
  have h0 : J.quotientStarHom (circleRoot r) * J.quotientStarHom (circleRoot r) *
      J.quotientStarHom k = 0 := by
    have h1 := (J.quotientStarHom_eq_zero).mpr hk
    rw [map_mul, map_mul, map_sub, map_one] at h1
    rwa [h.root_sq]
  have hs : star (J.quotientStarHom (circleRoot r)) = J.quotientStarHom (circleRoot r) := by
    rw [← map_star, star_circleRoot]
  refine star_mul_self_eq_zero.mp ?_
  rw [star_mul, hs, mul_assoc, ← mul_assoc (J.quotientStarHom (circleRoot r)), h0, mul_zero]

omit h [PartialOrder A] [StarOrderedRing A] in
theorem mem_of_quotient_eq {x y : A} (e : J.quotientStarHom x = J.quotientStarHom y) :
    x - y ∈ J.ideal :=
  (J.quotientStarHom_eq_zero).mp (by rw [map_sub, e, sub_self])

omit h [PartialOrder A] [StarOrderedRing A] in
theorem mem_of_quotient_eq_zero {x : A} (e : J.quotientStarHom x = 0) : x ∈ J.ideal :=
  (J.quotientStarHom_eq_zero).mp e

omit [PartialOrder A] [StarOrderedRing A] in
theorem adjoint_diagonal : star r - r ∈ J.ideal := by
  rw [h.selfAdjoint.star_eq, sub_self]
  exact J.ideal.zero_mem

omit [PartialOrder A] [StarOrderedRing A] in
theorem adjoint_complement : star (1 - r) - (1 - r) ∈ J.ideal := by
  rw [star_sub, star_one, h.selfAdjoint.star_eq, sub_self]
  exact J.ideal.zero_mem

theorem adjoint_upper : star (circleRoot r * W) - circleRoot r * star W ∈ J.ideal := by
  refine mem_of_quotient_eq ?_
  rw [star_mul, star_circleRoot, map_mul, map_mul]
  exact h.root_commute_star.eq.symm

theorem adjoint_lower : star (circleRoot r * star W) - circleRoot r * W ∈ J.ideal := by
  refine mem_of_quotient_eq ?_
  rw [star_mul, star_star, star_circleRoot, map_mul, map_mul]
  exact h.root_commute.eq.symm

theorem square_first :
    r * r + circleRoot r * star W * (circleRoot r * W) - r ∈ J.ideal := by
  refine mem_of_quotient_eq_zero ?_
  have hz := h.root_mul_eq_zero h.isometry
  rw [map_sub, map_add]
  simp only [map_mul, map_sub, map_one] at hz ⊢
  set b := J.quotientStarHom (circleRoot r)
  set R := J.quotientStarHom r
  set w := J.quotientStarHom W
  set z := J.quotientStarHom (star W)
  have hbz : b * z = z * b := h.root_commute_star.eq
  have hsq : b * b = R * (1 - R) := h.root_sq
  have e1 : b * z * (b * w) = b * b * (z * w) := by
    rw [mul_assoc b z, ← mul_assoc z b, ← hbz]
    noncomm_ring
  have e2 : R * R + b * b * (z * w) - R = b * (b * (z * w - 1)) := by
    have e3 : b * (b * (z * w - 1)) = b * b * (z * w) - b * b := by
      noncomm_ring
    rw [e3, hsq]
    noncomm_ring
  rw [e1, e2, hz, mul_zero]

theorem square_upper :
    r * (circleRoot r * star W) + circleRoot r * star W * (1 - r) - circleRoot r * star W ∈
      J.ideal := by
  refine mem_of_quotient_eq_zero ?_
  rw [map_sub, map_add]
  simp only [map_mul, map_sub, map_one]
  set b := J.quotientStarHom (circleRoot r)
  set R := J.quotientStarHom r
  set z := J.quotientStarHom (star W)
  have hbR : b * R = R * b := h.root_commute_radius.eq
  have hRz : R * z = z * R := h.quotient_commute_star.eq
  have e1 : R * (b * z) = b * (R * z) := by
    rw [← mul_assoc, ← hbR, mul_assoc]
  have e2 : R * (b * z) + b * z * (1 - R) - b * z = b * (R * z - z * R) := by
    rw [e1]
    noncomm_ring
  rw [e2, hRz, sub_self, mul_zero]

theorem square_lower :
    circleRoot r * W * r + (1 - r) * (circleRoot r * W) - circleRoot r * W ∈ J.ideal := by
  refine mem_of_quotient_eq_zero ?_
  rw [map_sub, map_add]
  simp only [map_mul, map_sub, map_one]
  set b := J.quotientStarHom (circleRoot r)
  set R := J.quotientStarHom r
  set w := J.quotientStarHom W
  have hbR : b * R = R * b := h.root_commute_radius.eq
  have hRw : R * w = w * R := h.quotient_commute.eq
  have e1 : (1 - R) * (b * w) = b * ((1 - R) * w) := by
    rw [← mul_assoc, ← mul_assoc, sub_mul, mul_sub, one_mul, mul_one, hbR]
  have e2 : b * w * R + (1 - R) * (b * w) - b * w = b * (w * R - R * w) := by
    rw [e1]
    noncomm_ring
  rw [e2, hRw, sub_self, mul_zero]

theorem square_second :
    circleRoot r * W * (circleRoot r * star W) + (1 - r) * (1 - r) - (1 - r) ∈ J.ideal := by
  refine mem_of_quotient_eq_zero ?_
  have hz := h.root_mul_eq_zero h.coisometry
  rw [map_sub, map_mul, map_one] at hz
  rw [map_sub, map_add]
  simp only [map_mul, map_sub, map_one]
  set b := J.quotientStarHom (circleRoot r)
  set R := J.quotientStarHom r
  set w := J.quotientStarHom W
  set z := J.quotientStarHom (star W)
  have hbw : b * w = w * b := h.root_commute.eq
  have hsq : b * b = R * (1 - R) := h.root_sq
  have e1 : b * w * (b * z) = b * b * (w * z) := by
    rw [mul_assoc b w, ← mul_assoc w b, ← hbw]
    noncomm_ring
  have e2 : b * b * (w * z) + (1 - R) * (1 - R) - (1 - R) = b * (b * (w * z - 1)) := by
    have e3 : b * (b * (w * z - 1)) = b * b * (w * z) - b * b := by
      noncomm_ring
    rw [e3, hsq]
    noncomm_ring
  rw [e1, e2, hz, mul_zero]

section Translate

variable (τ : A →⋆ₐ[ℂ] A) (hτ : Continuous τ) (hr : τ r - r ∈ J.ideal)

include hτ hr

theorem translate_root : τ (circleRoot r) - circleRoot r ∈ J.ideal := by
  refine mem_of_quotient_eq ?_
  have hs := h.selfAdjoint.map τ
  have hsp : _root_.spectrum ℝ (τ r) ⊆ Icc 0 1 :=
    (AlgHom.spectrum_apply_subset (τ.toAlgHom.restrictScalars ℝ) r).trans h.spectrum
  have hq : J.quotientStarHom (τ r) = J.quotientStarHom r := by
    rw [← sub_eq_zero, ← map_sub]
    exact (J.quotientStarHom_eq_zero).mpr hr
  have h1 : J.quotientStarHom (circleRoot (τ r)) =
      cfc (fun t : ℝ => Real.sqrt (t * (1 - t))) (J.quotientStarHom (τ r)) :=
    J.quotientStarHom.map_cfc _ (τ r) (hf := continuous_circleProfileRoot.continuousOn)
      (hφ := J.quotientStarHom_continuous) (ha := hs) (hφa := hs.map J.quotientStarHom)
  rw [circleRoot_map τ hτ h.selfAdjoint, h1, hq, h.quotient_root]

theorem translate_upper {V V' : A} (hV : r * (1 - r) * (V' - V) ∈ J.ideal) :
    τ (circleRoot r) * V' - circleRoot r * V ∈ J.ideal := by
  refine mem_of_quotient_eq ?_
  have hq : J.quotientStarHom (τ (circleRoot r)) = J.quotientStarHom (circleRoot r) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (J.quotientStarHom_eq_zero).mpr (h.translate_root τ hτ hr)
  have h0 := h.root_mul_eq_zero hV
  rw [map_sub, mul_sub, sub_eq_zero] at h0
  rw [map_mul, map_mul, hq]
  exact h0

omit h hτ [PartialOrder A] [StarOrderedRing A] in
theorem translate_complement : (1 - τ r) - (1 - r) ∈ J.ideal := by
  have e : (1 - τ r) - (1 - r) = -(τ r - r) := by
    abel
  rw [e]
  exact J.ideal.neg_mem hr

end Translate

end CircleData

end Bost.Asymptotic
