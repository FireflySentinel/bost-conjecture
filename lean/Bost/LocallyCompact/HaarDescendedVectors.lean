module

public import Bost.LocallyCompact.HaarLinkingDescentOperator
public import Bost.LocallyCompact.HaarLinkingCountableGeneration
public import Bost.LocallyCompact.HaarAdjointableDescentHom

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic

section ActsByLeftMul

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (p q : D) (hq : IsSelfAdjoint q)
    (S : NonUnitalStarSubalgebra ℂ D) (hS : IsClosed (S : Set D))

def ActsByLeftMul (U : (restrictedRectangularHilbertModule p q hq S hS).adjointable) (a : D) : Prop :=
  ∀ w : ↥(restrictedRectangularCorner p q S),
    (show ↥(restrictedRectangularCorner p q S) from U.val w).val = a * w.val

theorem actsByLeftMul_leftMultiplierAdjointable (a : D) (h₁ : p*a = a) (h₂ : ∀ x ∈ S, a*x ∈ S)
    (h₃ : p*star a = star a) (h₄ : ∀ x ∈ S, star a*x ∈ S) :
    ActsByLeftMul p q hq S hS (leftMultiplierAdjointable p q hq S hS a h₁ h₂ h₃ h₄) a :=
  fun _ => rfl

theorem actsByLeftMul_leftMultiplierRepresentation {A : Type*} [NonUnitalRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] (φ : A →⋆ₙₐ[ℂ] D) (hpφ : ∀ a, p*φ a = φ a)
    (hφ : ∀ a x, x ∈ S → φ a*x ∈ S) (a : A) :
    ActsByLeftMul p q hq S hS (leftMultiplierRepresentation p q hq S hS φ hpφ hφ a) (φ a) :=
  fun _ => rfl

theorem adjointable_eq_of_actsByLeftMul {U V : (restrictedRectangularHilbertModule p q hq S hS).adjointable}
    {a : D} (hU : ActsByLeftMul p q hq S hS U a) (hV : ActsByLeftMul p q hq S hS V a) : U = V :=
  Subtype.ext (ContinuousLinearMap.ext fun w => Subtype.ext ((hU w).trans (hV w).symm))

end ActsByLeftMul

end Bost.Analytic

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "Y" => E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "P" => haarRegularCovariant E.linkingModule.normContinuousEndomorphismAction μ
  (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)) (NonUnitalStarAlgHom.norm_apply_le (ρ))

theorem firstLinkingMultiplier_mul_rectangularVector (T : E.hilbert.adjointable)
    (hT : Continuous fun g : G => E.translate g T) (x : Lp E.hilbert.V 1 μ) :
    (P).representation (E.firstLinkingMultiplier T hT) * (E.haarCompactLinkingRectangularVectorCLM μ x).val =
      (E.haarCompactLinkingRectangularVectorCLM μ (T.val.compLpL 1 μ x)).val :=
  (congrArg (_ * ·) (congrArg Subtype.val (E.haarCompactLinkingRectangularVectorCLM_apply μ x))).trans
    ((E.haarDescendAdjointable_integratedValue μ T hT x).trans
      (congrArg Subtype.val (E.haarCompactLinkingRectangularVectorCLM_apply μ (T.val.compLpL 1 μ x))).symm)

theorem actsByLeftMul_haarDescendAdjointable (T : E.hilbert.adjointable)
    (hT : Continuous fun g : G => E.translate g T) :
    ActsByLeftMul _ _ _ _ _ (E.haarDescendAdjointable μ T hT)
      ((P).representation (E.firstLinkingMultiplier T hT)) := by
  unfold haarDescendAdjointable haarCompactLinkingLeftOperator
  exact actsByLeftMul_leftMultiplierAdjointable _ _ _ _ _ _ _ _ _ _

theorem haarAdjointableDescentHom_mkNormContinuousEndomorphism (T : E.hilbert.adjointable)
    (hT : Continuous fun g : G => E.translate g T) : type_of% (
    adjointable_eq_of_actsByLeftMul _ _ _ _ _
      (actsByLeftMul_leftMultiplierRepresentation _ _ _ _ _ (E.regularFirstMultiplierHom μ)
        (E.regularFirstMultiplierHom_left μ) (E.regularFirstMultiplierHom_mul_mem μ)
        (E.mkNormContinuousEndomorphism T hT))
      (E.actsByLeftMul_haarDescendAdjointable μ T hT)) :=
  adjointable_eq_of_actsByLeftMul _ _ _ _ _
    (actsByLeftMul_leftMultiplierRepresentation _ _ _ _ _ (E.regularFirstMultiplierHom μ)
      (E.regularFirstMultiplierHom_left μ) (E.regularFirstMultiplierHom_mul_mem μ)
      (E.mkNormContinuousEndomorphism T hT))
    (E.actsByLeftMul_haarDescendAdjointable μ T hT)

end Bost.Analytic.EquivariantHilbertModule
