module

public import Bost.Analytic.GradedSectionMultiplier
public import Bost.MeyerNest.GradedPullback
public import Bost.MeyerNest.CliffordUngradedProduct

@[expose] public noncomputable section

open Bost.Analytic Bost.LocallyCompact ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Lafforgue.Chart

section

variable {X A : Type} [TopologicalSpace X] [CStarAlgebra A]
  (Γ : A) (hΓ : star Γ = Γ) (hΓsq : Γ*Γ = 1)

include hΓ hΓsq in
private theorem gradingElement_mem_unitary : Γ ∈ unitary A :=
  Unitary.mem_iff.mpr ⟨by rw [hΓ,hΓsq],by rw [hΓ,hΓsq]⟩

def unitaryRightSection (f : C₀(X,A)) : C₀(X,A) :=
  ⟨⟨fun x => f x*Γ,f.continuous.mul continuous_const⟩,by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp f.zero_at_infty') ε hε] with x hx
    rw [dist_zero_right] at hx ⊢
    change ‖f x*Γ‖ < ε
    rw [CStarRing.norm_mul_mem_unitary _ (gradingElement_mem_unitary Γ hΓ hΓsq)]
    exact hx⟩

def unitaryRightSectionIsometry : C₀(X,A) →ₗᵢ[ℂ] C₀(X,A) where
  toFun := unitaryRightSection Γ hΓ hΓsq
  map_add' f h := ZeroAtInftyContinuousMap.ext fun x => add_mul (f x) (h x) Γ
  map_smul' z f := ZeroAtInftyContinuousMap.ext fun x => smul_mul_assoc z (f x) Γ
  norm_map' f := by
    let h := unitaryRightSection Γ hΓ hΓsq f
    have he (x : X) : ‖h x‖ = ‖f x‖ :=
      CStarRing.norm_mul_mem_unitary _ (gradingElement_mem_unitary Γ hΓ hΓsq)
    apply le_antisymm
    · exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x =>
        (he x).trans_le (f.toBCF.norm_coe_le_norm x)
    · exact (BoundedContinuousFunction.norm_le (norm_nonneg h)).mpr fun x =>
        (he x).symm.trans_le (h.toBCF.norm_coe_le_norm x)

local notation "R" => unitaryRightSectionIsometry (X:=X) Γ hΓ hΓsq

theorem unitaryRightSectionIsometry_apply (f : C₀(X,A)) (x : X) : R f x = f x*Γ := rfl

theorem unitaryRightSection_involutive : Function.Involutive R := fun f =>
  ZeroAtInftyContinuousMap.ext fun x => by
    rw [unitaryRightSectionIsometry_apply,unitaryRightSectionIsometry_apply,mul_assoc,hΓsq,mul_one]

variable (P : C₀(X,A) → C₀(X,A)) (hP : ∀ f x, P f x = Γ*f x*Γ)

include hP in
theorem unitaryRightSection_mul (f u : C₀(X,A)) : R (u*f) = R u*P f :=
  ZeroAtInftyContinuousMap.ext fun x => by
    rw [ZeroAtInftyContinuousMap.mul_apply,unitaryRightSectionIsometry_apply,
      unitaryRightSectionIsometry_apply,ZeroAtInftyContinuousMap.mul_apply,hP]
    calc
      u x*f x*Γ = u x*((Γ*Γ)*f x*Γ) := by rw [hΓsq,one_mul,mul_assoc]
      _ = (u x*Γ)*(Γ*f x*Γ) := by simp only [mul_assoc]

include hP in
theorem unitaryRightSection_inner (f u : C₀(X,A)) : star (R f)*R u = P (star f*u) :=
  ZeroAtInftyContinuousMap.ext fun x => by
    rw [ZeroAtInftyContinuousMap.mul_apply,ZeroAtInftyContinuousMap.star_apply,
      unitaryRightSectionIsometry_apply,unitaryRightSectionIsometry_apply,hP,
      ZeroAtInftyContinuousMap.mul_apply,ZeroAtInftyContinuousMap.star_apply,star_mul,hΓ]
    simp only [mul_assoc]

include hΓsq hP in
theorem unitaryRightSection_grading (f : C₀(X,A)) : R (P f) = P (R f) :=
  ZeroAtInftyContinuousMap.ext fun x => by
    rw [unitaryRightSectionIsometry_apply,hP,hP,unitaryRightSectionIsometry_apply]
    simp only [mul_assoc]

theorem unitaryRightSection_operator (f : X → A) (hf : Continuous f) (hBound : ∀ x, ‖f x‖ ≤ 1)
    (u : C₀(X,A)) : R ((sectionMultiplierOp f hf hBound).val u) =
      (sectionMultiplierOp f hf hBound).val (R u) :=
  ZeroAtInftyContinuousMap.ext fun x => by
    rw [unitaryRightSectionIsometry_apply,sectionMultiplierOp_apply,sectionMultiplierOp_apply,
      unitaryRightSectionIsometry_apply,mul_assoc]

variable {K : Type} [Group K] [TopologicalSpace K] [MulAction K X] [ContinuousSMul K X]
  (T : SectionTransport K X A)

theorem unitaryRightSection_equivariant (g : K) (hfix : ∀ x, T.transport g x Γ = Γ)
    (f : C₀(X,A)) : R (T.action g f) = T.action g (R f) :=
  ZeroAtInftyContinuousMap.ext fun x => by
    rw [unitaryRightSectionIsometry_apply,T.action_apply,T.action_apply,
      unitaryRightSectionIsometry_apply,map_mul,hfix]

end

section

variable {H K B : Type} [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
  [NonUnitalCStarAlgebra B] [TopologicalSpace.SeparableSpace B]
  {β : IsometricAction ℂ K B} [β.PreservesStar] [β.StronglyContinuous] (κ : CoefficientGrading β)

local instance rightMultiplierOperatorStar :
    StarRing (selfHilbertModule (𝕜 := ℂ) (B := B)).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _

variable (F : (selfHilbertModule (𝕜 := ℂ) (B := B)).adjointable)
  (hOdd : ∀ b, κ.grade (F.val b) = -F.val (κ.grade b))
  (hSA : star F = F)
  (hSq : (F.val*F.val-1) ∈ (selfHilbertModule (𝕜 := ℂ) (B := B)).compactOperators)
  (hEquiv : ∀ g, (selfEquivariantModule β).translateMap g F.val-F.val ∈
    (selfHilbertModule (𝕜 := ℂ) (B := B)).compactOperators)
  (hCont : Continuous fun g : K => (selfEquivariantModule β).translateMap g F.val-F.val)
  (q : H →* K) (hq : Continuous q) (R : B →ₗᵢ[ℂ] B)
  (hSquare : Function.Involutive R)
  (hRight : ∀ b e : B, R (e*b) = R e*κ.grade b)
  (hInner : ∀ e f : B, star (R e)*R f = κ.grade (star e*f))
  (hEquivariant : ∀ (g : H) (e : B), R (β (q g) e) = β (q g) (R e))
  (hGrading : ∀ e, R (κ.grade e) = κ.grade (R e))
  (hOperator : ∀ e, R (F.val e) = F.val (R e))

def multiplierCycleRightGrading : MeyerNest.RightGradingMultiplier
    ((gradedMultiplierCycle κ F hOdd hSA hSq hEquiv hCont).pullbackGroup q hq) where
  map := R
  square := hSquare
  right := hRight
  inner := hInner
  equivariant := hEquivariant
  grading := hGrading
  representation z e := R.map_smul z e
  operator := hOperator

end

section

variable {X A H K : Type} [TopologicalSpace X] [T2Space X] [CStarAlgebra A]
  [TopologicalSpace.SeparableSpace C₀(X,A)] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [MulAction K X] [ContinuousSMul K X] (T : SectionTransport K X A)
  (Γ : A) (hΓ : star Γ = Γ) (hΓsq : Γ*Γ = 1)
  (f : X → A) (hf : Continuous f) (hBound : ∀ x, ‖f x‖ ≤ 1)
  (κ : CoefficientGrading T.action) (p : A →⋆ₐ[ℂ] A)
  (hκ : ∀ u x, κ.grade u x = p (u x)) (hp : ∀ b, Γ*b*Γ = p b)
  (hEven : ∀ x, star (f x)=f x) (hOdd : ∀ x, p (f x) = -f x) (D : C₀(X,A))
  (hD : ∀ x, f x*f x-1 = D x) (Gd : K → C₀(X,A))
  (hGd : ∀ g x, T.transport g x (f (g⁻¹ • x))-f x = Gd g x) (hGdCont : Continuous Gd)
  (q : H →* K) (hq : Continuous q) (hfix : ∀ g x, T.transport (q g) x Γ = Γ)

def sectionCycleRightGrading : MeyerNest.RightGradingMultiplier
    ((gradedSectionMultiplierCycle T f hf hBound κ p hκ hEven hOdd D hD Gd hGd hGdCont).pullbackGroup q hq) :=
  have hP : ∀ (u : C₀(X,A)) (x : X), κ.grade u x = Γ*u x*Γ := fun u x => (hκ u x).trans (hp (u x)).symm
  multiplierCycleRightGrading κ (sectionMultiplierOp f hf hBound) _ _ _ _ _ q hq
    (unitaryRightSectionIsometry Γ hΓ hΓsq)
    (unitaryRightSection_involutive Γ hΓ hΓsq)
    (fun b e => unitaryRightSection_mul Γ hΓ hΓsq κ.grade hP b e)
    (unitaryRightSection_inner Γ hΓ hΓsq κ.grade hP)
    (fun g => unitaryRightSection_equivariant Γ hΓ hΓsq T (q g) (hfix g))
    (unitaryRightSection_grading Γ hΓ hΓsq κ.grade hP)
    (unitaryRightSection_operator Γ hΓ hΓsq f hf hBound)

end

end Bost.Lafforgue.Chart
