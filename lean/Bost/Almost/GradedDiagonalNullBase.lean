module

public import Bost.Almost.GradedInducedIdentity
public import Bost.Analytic.GradedCoefficientEquiv
public import Bost.KK.External.DiagonalC0TensorGrading
public import Bost.LocallyCompact.InducedSectionTransport

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External Bost.LocallyCompact OAI.WeakPureInfiniteness
open TopologicalSpace MeasureTheory MeasureTheory.Measure CategoryTheory.Limits
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Lafforgue.Dirac

universe w v in
theorem exists_gradedNull_of_coefficientTransport {H : Type} {A C : Type v} [Group H] [TopologicalSpace H]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C] {αA : IsometricAction ℂ H A} {αC : IsometricAction ℂ H C}
    {κA : CoefficientGrading αA} {κC : CoefficientGrading αC} (E : IsometricStarAlgebraEquiv ℂ A C)
    (hE : ∀ g a, E.toLinearIsometryEquiv (αA g a) = αC g (E.toLinearIsometryEquiv a))
    (hG : ∀ a, E.toLinearIsometryEquiv (κA.grade a) = κC.grade (E.toLinearIsometryEquiv a))
    (c d : GradedKasparovCycle.{w,0,v,v} κA κA) (hi : GradedHomomorphismIdentity κA c) (hd : Subsingleton d.E.hilbert.V)
    (hr : GradedClassRel c d) :
    ∃ c' d' : GradedKasparovCycle.{w,0,v,v} κC κC,
      Nonempty (GradedHomomorphismIdentity κC c') ∧ Subsingleton d'.E.hilbert.V ∧ GradedClassRel c' d' :=
  ⟨c.coefficientTransport E E hE hE hG hG, d.coefficientTransport E E hE hE hG hG,
    ⟨GradedHomomorphismIdentity.coefficientTransport E hE hG c hi⟩, hd,
    GradedClassRel.coefficientTransport E E hE hE hG hG hr⟩

variable {G X B D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D] [SeparableSpace B] [SeparableSpace D]
  (α : IsometricAction ℂ G B) [α.PreservesStar] [α.StronglyContinuous]
  (T : SectionTransport G X D) (γ : D →⋆ₙₐ[ℂ] D) (hγ : Function.Involutive γ)
  (hComm : ∀ g x d, γ (T.transport g x d) = T.transport g x (γ d))
  (K : Subgroup G) (e : (G ⧸ K) ≃ₜ X) (he : ∀ (g : G) (q : G ⧸ K), e (g • q) = g • e q)

local notation "β" => α.pullbackGroup K.subtype
local instance gradedDiagonalRestrictionStar : (β).PreservesStar := ⟨fun k a => IsometricAction.PreservesStar.map_star (α := α) (k:G) a⟩
local instance gradedDiagonalRestrictionContinuous : (β).StronglyContinuous :=
  IsometricAction.StronglyContinuous.pullbackGroup inferInstance K.subtype continuous_subtype_val

local notation "ν" => T.stabilizerAction K e he
local notation "R" => diagonalTensorTransport α T
local notation "C" => C₀(X,MinimalTensor B D)
local notation "Cκ" => diagonalTensorGrading α T γ hγ hComm

def stabilizerCoefficientGrading : CoefficientGrading (ν) where
  grade := γ
  involutive := hγ
  equivariant k d := hComm k (e (QuotientGroup.mk (1:G))) d

local notation "κ" => stabilizerCoefficientGrading T γ hγ hComm K e he
local notation "M" => minimalAction (β) (ν)
local notation "Mκ" => minimalCoefficientGrading (κ) (β)

def diagonalSectionInducedEquiv : IsometricStarAlgebraEquiv ℂ (Induced K (M)) (C) := by
  let E : Induced K (M) ≃⋆ₐ[ℂ] (C) := (SectionTransport.inducedTransportEquiv (R) K e he).symm
  exact {
    toLinearIsometryEquiv := {
      toFun := E
      invFun := E.symm
      left_inv := E.symm_apply_apply
      right_inv := E.apply_symm_apply
      map_add' := map_add E
      map_smul' := map_smul E
      norm_map' := StarAlgEquiv.norm_map E }
    map_mul := map_mul E
    map_star := map_star E }

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [ContinuousSMul G X] [SeparableSpace B] [SeparableSpace D] in
private theorem diagonalSectionInducedEquiv_apply_inv (b : Induced K (M)) :
    SectionTransport.inducedTransportHom (R) K e he ((diagonalSectionInducedEquiv α T K e he).toLinearIsometryEquiv b) = b :=
  (SectionTransport.inducedTransportEquiv (R) K e he).apply_symm_apply b

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [SeparableSpace B] [SeparableSpace D] in
theorem diagonalSectionInducedEquiv_equivariant (g : G) (b : Induced K (M)) :
    (diagonalSectionInducedEquiv α T K e he).toLinearIsometryEquiv (inducedAction K (M) g b) =
      (SectionTransport.action (R)) g ((diagonalSectionInducedEquiv α T K e he).toLinearIsometryEquiv b) := by
  apply (SectionTransport.inducedTransportEquiv (R) K e he).injective
  change SectionTransport.inducedTransportHom (R) K e he ((diagonalSectionInducedEquiv α T K e he).toLinearIsometryEquiv (inducedAction K (M) g b)) =
    SectionTransport.inducedTransportHom (R) K e he ((SectionTransport.action (R)) g ((diagonalSectionInducedEquiv α T K e he).toLinearIsometryEquiv b))
  rw [diagonalSectionInducedEquiv_apply_inv,SectionTransport.inducedTransportHom_equivariant,diagonalSectionInducedEquiv_apply_inv]
  rfl

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [SeparableSpace B] [SeparableSpace D] in
theorem diagonalSectionInducedEquiv_grade (f : Induced K (M)) :
    (diagonalSectionInducedEquiv α T K e he).toLinearIsometryEquiv ((inducedCoefficientGrading K (Mκ)).grade f) =
      (Cκ).grade ((diagonalSectionInducedEquiv α T K e he).toLinearIsometryEquiv f) := by
  apply (SectionTransport.inducedTransportEquiv (R) K e he).injective
  let b := (diagonalSectionInducedEquiv α T K e he).toLinearIsometryEquiv f
  change SectionTransport.inducedTransportHom (R) K e he
    ((diagonalSectionInducedEquiv α T K e he).toLinearIsometryEquiv ((inducedCoefficientGrading K (Mκ)).grade f)) =
      SectionTransport.inducedTransportHom (R) K e he ((Cκ).grade b)
  rw [diagonalSectionInducedEquiv_apply_inv]
  have hf := diagonalSectionInducedEquiv_apply_inv α T K e he f
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro g
  change diagonalFiberGrade (N := B) γ ((f:G →ᵇ MinimalTensor B D) g) =
    minimalSectionTransport α T g⁻¹ (e (QuotientGroup.mk (1:G)))
      (diagonalFiberGrade γ (b (e (QuotientGroup.mk g))))
  rw [← diagonalFiberGrade_transport α T γ hComm]
  exact congrArg (diagonalFiberGrade γ) (congrArg (fun t : Induced K (M) => (t:G →ᵇ MinimalTensor B D) g) hf).symm

end Bost.Lafforgue.Dirac
