module

public import Bost.Almost.GradedInductionHomotopy
public import Bost.Analytic.GradedHomomorphismIdentity
public import Bost.Almost.InducedDiagonalNull
public import Bost.KK.External.ExteriorHomomorphism

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness ContinuousLinearMap TopologicalSpace
open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped BoundedContinuousFunction

namespace Bost.Lafforgue.Dirac

universe u

section SectionIso

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G) [NonUnitalCStarAlgebra B]
  {β : IsometricAction ℂ K B} [β.PreservesStar] (E : EquivariantHilbertModule β)
  (L : E.hilbert.V ≃ₗᵢ[ℂ] B)
  (hL : ∀ k x, L (E.act k x) = β k (L x))

def inducedModuleToCoefficient (x : InducedSections K E) : Induced K β := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (fun g => L (x.val g))
    (L.continuous.comp x.val.continuous) ‖x‖
    (fun g => (L.norm_map _).trans_le (inducedSection_norm_apply_le K E x g))
  refine ⟨f,⟨fun g k => ?_,(inducedSection_vanishes K E x).mono (fun g => (L.norm_map (x.val g)).le)⟩⟩
  change L (x.val (g*k)) = β k⁻¹ (L (x.val g))
  rw [inducedSection_apply_mul,hL]

def inducedCoefficientToModule (b : Induced K β) : InducedSections K E := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (fun g => L.symm ((b:G →ᵇ B) g))
    (L.symm.continuous.comp b.val.continuous) ‖b‖
    (fun g => (L.symm.norm_map _).trans_le (b.norm_apply_le g))
  refine ⟨f,⟨fun g k => ?_,b.vanishes.mono (fun g => (L.symm.norm_map ((b:G →ᵇ B) g)).le)⟩⟩
  apply L.injective
  change L (L.symm ((b:G →ᵇ B) (g*k))) = L (E.act k⁻¹ (L.symm ((b:G →ᵇ B) g)))
  rw [L.apply_symm_apply,hL,L.apply_symm_apply,b.apply_mul]

def inducedModuleCoefficientIso : InducedSections K E ≃ₗᵢ[ℂ] Induced K β where
  toFun := inducedModuleToCoefficient K E L hL
  invFun := inducedCoefficientToModule K E L hL
  left_inv x := Subtype.ext (BoundedContinuousFunction.ext fun g => L.symm_apply_apply (x.val g))
  right_inv b := Subtype.ext (BoundedContinuousFunction.ext fun g => L.apply_symm_apply ((b:G →ᵇ B) g))
  map_add' x y := Subtype.ext (BoundedContinuousFunction.ext fun g => map_add L (x.val g) (y.val g))
  map_smul' a x := Subtype.ext (BoundedContinuousFunction.ext fun g => map_smul L a (x.val g))
  norm_map' x := by
    change ‖inducedModuleToCoefficient K E L hL x‖ = ‖x‖
    exact le_antisymm
      ((BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr fun g =>
        (L.norm_map (x.val g)).trans_le (inducedSection_norm_apply_le K E x g))
      ((BoundedContinuousFunction.norm_le (norm_nonneg (inducedModuleToCoefficient K E L hL x))).mpr fun g =>
        (L.norm_map (x.val g)).symm.trans_le ((inducedModuleToCoefficient K E L hL x).norm_apply_le g))

omit [IsTopologicalGroup G] in
@[simp] theorem inducedModuleCoefficientIso_apply (x : InducedSections K E) (g : G) :
    ((inducedModuleCoefficientIso K E L hL x : Induced K β) : G →ᵇ B) g = L (x.val g) := rfl

end SectionIso

section TrivialGrading

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  (c : ContinuousKasparovCycle α β) (κ : CoefficientGrading α)

theorem gradedExteriorRep_of_grading_one (h : c.grading = 1) (a : A) :
    gradedExteriorRep c κ a = c.toKasparovCycle.adjointableRepresentation a := by
  have hP : gradingProjection c.grading = 1 := by
    rw [h]
    unfold gradingProjection
    rw [← two_smul ℂ (1 : c.E.hilbert.adjointable),smul_smul]
    norm_num
  rw [gradedExteriorRep_apply,hP,sub_self,zero_mul,add_zero,one_mul]

end TrivialGrading

section Identity

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (K : Subgroup G) [MeasurableSpace K] [BorelSpace K]
  {B : Type u} [NonUnitalCStarAlgebra B] [SeparableSpace B]
  {β : IsometricAction ℂ K B} [β.PreservesStar]
  (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G)) (P : InducedCutoffPartition K μ hK)
  (κ : CoefficientGrading β) (c : ContinuousKasparovCycle.{0,0,u,u,u} β β) (j : GradingTransport c κ κ)
  (L : c.E.hilbert.V ≃ₗᵢ[ℂ] B)
  (hi : ∀ x y, star (L x) * L y = c.E.hilbert.inner x y)
  (hr : ∀ x b, L (c.E.hilbert.right b x) = L x * b)
  (he : ∀ k x, L (c.E.act k x) = β k (L x))
  (hj : ∀ x, L (j.J x) = κ.grade (L x))
  (hrep : ∀ b x, L (c.representation b x) = b * L x)
  (hΓ : c.grading = 1) (hF : c.operator = 0)

local notation "Q" => gradedInducedOrdinary K μ hK P c
local notation "z" => gradedInducedCycle K μ hK P κ κ c j
local notation "U" => inducedModuleCoefficientIso K c.E L he

local instance : c.localSelfAdjointCycle.E.StronglyContinuous := c.localSelfAdjointCycle.continuous_module

include hΓ in
theorem gradedInducedOrdinary_grading_one : (Q).grading = 1 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro g
  change c.grading.val (x.val g) = x.val g
  rw [hΓ]
  rfl

include hF in
theorem gradedInducedOrdinary_operator_zero : (Q).operator = 0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro g
  change inducedAverageCLM K c.localSelfAdjointCycle.E μ hK P c.localSelfAdjointCycle.operator.val g (x.val g) = 0
  have hz : c.localSelfAdjointCycle.operator.val = 0 := by
    change c.toKasparovCycle.selfAdjointCycle.operator.val = _
    rw [c.toKasparovCycle.selfAdjointCycle_operator_eq]
    change (((1/2:ℝ):ℂ) • (c.operator+star c.operator)).val = _
    rw [hF,star_zero,add_zero,smul_zero]
    rfl
  rw [hz]
  change ∫ k : K, P.kernel g k • c.E.act k (0:c.E.hilbert.V) ∂μ = 0
  simp only [map_zero,smul_zero,integral_zero]

include hi hr hj hrep hΓ hF in
def gradedInducedIdentity : GradedHomomorphismIdentity (inducedCoefficientGrading K κ) (z) where
  map := U
  inner x y := Subtype.ext (BoundedContinuousFunction.ext fun g => hi (x.val g) (y.val g))
  right x b := Subtype.ext (BoundedContinuousFunction.ext fun g => hr (x.val g) ((b:G →ᵇ B) g))
  equivariant g x := Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
  grading x := by
    change U ((Q).grading.val ((gradedInducedTransport K μ hK P κ κ c j).J x)) = _
    rw [gradedInducedOrdinary_grading_one K μ hK P c hΓ]
    exact Subtype.ext (BoundedContinuousFunction.ext fun g => hj (x.val g))
  representation b x := by
    change U ((gradedExteriorRep (Q) (inducedCoefficientGrading K κ) b).val x) = _
    rw [gradedExteriorRep_of_grading_one (Q) _ (gradedInducedOrdinary_grading_one K μ hK P c hΓ)]
    exact Subtype.ext (BoundedContinuousFunction.ext fun g => hrep ((b:G →ᵇ B) g) (x.val g))
  operator x := by
    change (Q).operator.val x = 0
    rw [gradedInducedOrdinary_operator_zero K μ hK P c hF]
    rfl

end Identity

end Bost.Lafforgue.Dirac
