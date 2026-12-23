module

public import Bost.Analytic.GradedHomotopy
public import Bost.Analytic.GradedExteriorCycle
public import Bost.KK.External.QuotientCycle

@[expose] public noncomputable section

open Bost.Analytic ContinuousLinearMap TopologicalSpace

namespace Bost.KK.External.CoefficientQuotient

universe u v w

section DenseGrade

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (e : X →L[ℂ] Y) (J : X →ₗᵢ[ℂ] X)

def denseGradeMap : Y →L[ℂ] Y := LinearMap.extendOfNorm (e.toLinearMap.comp J.toLinearMap) e.toLinearMap

variable (hd : DenseRange e) (hn : ∀ x, ‖e (J x)‖ = ‖e x‖)

include hd hn in
theorem denseGradeMap_eval (x : X) : denseGradeMap e J (e x) = e (J x) := by
  apply LinearMap.extendOfNorm_eq hd _
  exact ⟨1,fun y => by rw [one_mul]; exact (hn y).le⟩

def denseGradeIsometry : Y →ₗᵢ[ℂ] Y where
  toLinearMap := (denseGradeMap e J).toLinearMap
  norm_map' x := by
    change ‖denseGradeMap e J x‖ = ‖x‖
    refine hd.induction_on x (isClosed_eq (denseGradeMap e J).continuous.norm continuous_norm) fun y => ?_
    rw [denseGradeMap_eval e J hd hn,hn]

theorem denseGradeIsometry_eval (x : X) : denseGradeIsometry e J hd hn (e x) = e (J x) :=
  denseGradeMap_eval e J hd hn x

local notation "L" => denseGradeIsometry e J hd hn

theorem denseGradeIsometry_square (h : ∀ x, J (J x) = x) (x : Y) : L (L x) = x := by
  refine hd.induction_on x (isClosed_eq ((L).continuous.comp (L).continuous) continuous_id) fun y => ?_
  rw [denseGradeIsometry_eval,denseGradeIsometry_eval,h]

theorem denseGradeIsometry_natural (f g : Y → Y) (hf : Continuous f) (hg : Continuous g)
    (f₀ g₀ : X → X) (h₁ : ∀ x, f (e x) = e (f₀ x)) (h₂ : ∀ x, g (e x) = e (g₀ x))
    (h : ∀ x, J (f₀ x) = g₀ (J x)) (x : Y) : L (f x) = g (L x) := by
  refine hd.induction_on x (isClosed_eq ((L).continuous.comp hf) (hg.comp (L).continuous)) fun y => ?_
  rw [h₁,denseGradeIsometry_eval,h,denseGradeIsometry_eval,h₂]

theorem denseGradeIsometry_pair {D D' : Type*} [TopologicalSpace D'] [T2Space D']
    (p : X → X → D) (q : Y → Y → D') (ψ : D → D')
    (b : D → D) (b' : D' → D') (hq : Continuous fun v : Y × Y => q v.1 v.2) (hb : Continuous b')
    (he : ∀ x y, q (e x) (e y) = ψ (p x y)) (hgrade : ∀ d, ψ (b d) = b' (ψ d))
    (h : ∀ x y, p (J x) (J y) = b (p x y)) (x y : Y) : q (L x) (L y) = b' (q x y) := by
  refine hd.induction_on₂
    (isClosed_eq (hq.comp (((L).continuous.comp continuous_fst).prodMk ((L).continuous.comp continuous_snd)))
      (hb.comp hq)) (fun a d => ?_) x y
  rw [denseGradeIsometry_eval,denseGradeIsometry_eval,he,he,h,hgrade]

end DenseGrade

variable {G A : Type*} [Group G] [TopologicalSpace G]
  {B : Type u} {C : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [PartialOrder C] [StarOrderedRing C] [SeparableSpace B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  (p : ContinuousKasparovCycle.{_,0,_,u,w} α β)
  (κA : CoefficientGrading α) (κB : CoefficientGrading β) (κC : CoefficientGrading γ)
  (j : GradingTransport p κA κB)
  (ψ : B →⋆ₙₐ[ℂ] C) (hs : Function.Surjective ψ)
  (he : ∀ g b, ψ (β g b) = γ g (ψ b))
  (hgrade : ∀ b, ψ (κB.grade b) = κC.grade (ψ b))

local notation "M" => p.E.hilbert
local notation "W" => hilb (M) ψ hs
local notation "ev" => evaluation (M) ψ hs
local notation "Q" => quotientCycle ψ hs he p

omit [SeparableSpace B] in
include hgrade in
theorem transport_norm (x : (M).V) : ‖ev (j.J x)‖ = ‖ev x‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [← (W).inner_norm,← (W).inner_norm,evaluation_inner,evaluation_inner,j.inner,hgrade,κC.norm_grade]

local notation "hn" => transport_norm p κA κB κC j ψ hs hgrade
local notation "hd" => dense_evaluation (M) ψ hs
local notation "Jq" => denseGradeIsometry (ev) j.J (hd) (hn)

include hgrade in
def quotientGradingTransport : GradingTransport (Q) κA κC where
  J := Jq
  square x := denseGradeIsometry_square (ev) j.J (hd) (hn) j.square x
  right x b := by
    obtain ⟨a,rfl⟩ := hs b
    exact denseGradeIsometry_natural (ev) j.J (hd) (hn)
      ((W).right (ψ a)) ((W).right (κC.grade (ψ a))) ((W).right (ψ a)).continuous
      ((W).right (κC.grade (ψ a))).continuous ((M).right a) ((M).right (κB.grade a))
      (fun y => (evaluation_right (M) ψ hs y a).symm) (fun y => by rw [← hgrade,evaluation_right])
      (fun y => j.right y a) x
  inner x y := denseGradeIsometry_pair (ev) j.J (hd) (hn) (M).inner (W).inner ψ κB.grade κC.grade
    (W).continuous_pairing (AddMonoidHomClass.isometry_of_norm κC.grade κC.norm_grade).continuous
    (evaluation_inner (M) ψ hs) hgrade j.inner x y
  equivariant g x :=
    denseGradeIsometry_natural (ev) j.J (hd) (hn) (act ψ hs p.E he g) (act ψ hs p.E he g)
      (act ψ hs p.E he g).continuous (act ψ hs p.E he g).continuous (p.E.act g) (p.E.act g)
      (act_eval ψ hs p.E he g) (act_eval ψ hs p.E he g) (j.equivariant g) x
  grading x :=
    denseGradeIsometry_natural (ev) j.J (hd) (hn) (operator (M) ψ hs p.grading).val (operator (M) ψ hs p.grading).val
      (operator (M) ψ hs p.grading).val.continuous (operator (M) ψ hs p.grading).val.continuous
      p.grading.val p.grading.val (operator_apply (M) ψ hs p.grading) (operator_apply (M) ψ hs p.grading) j.grading x
  operator x :=
    denseGradeIsometry_natural (ev) j.J (hd) (hn) (operator (M) ψ hs p.operator).val (operator (M) ψ hs p.operator).val
      (operator (M) ψ hs p.operator).val.continuous (operator (M) ψ hs p.operator).val.continuous
      p.operator.val p.operator.val (operator_apply (M) ψ hs p.operator) (operator_apply (M) ψ hs p.operator) j.operator x
  representation a x := by
    let R := p.toKasparovCycle.adjointableRepresentation a
    let S := p.toKasparovCycle.adjointableRepresentation (κA.grade a)
    exact denseGradeIsometry_natural (ev) j.J (hd) (hn) (operator (M) ψ hs R).val (operator (M) ψ hs S).val
      (operator (M) ψ hs R).val.continuous (operator (M) ψ hs S).val.continuous R.val S.val
      (operator_apply (M) ψ hs R) (operator_apply (M) ψ hs S) (j.representation a) x

include hgrade in
theorem quotientGradingTransport_eval (x : (M).V) :
    (quotientGradingTransport p κA κB κC j ψ hs he hgrade).J (ev x) = ev (j.J x) :=
  denseGradeIsometry_eval (ev) j.J (hd) (hn) x

end Bost.KK.External.CoefficientQuotient
