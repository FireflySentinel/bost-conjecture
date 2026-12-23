module

public import Bost.Amenable.HigsonKasparovOriginSectionLift
public import Bost.Amenable.HigsonKasparovExcitedPath
public import Bost.Amenable.HigsonKasparovDiracComposite

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement ContinuousField FockSpace
open Deformation (Time zeroFilter cutSuspended timeCut suspendedMatrixEvaluateAt_cutSuspended)

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (h : CompactWeight H)

variable {G : Type v} [Group G] [TopologicalSpace G] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

section Family

variable {J : Type*} [Preorder J] [IsDirectedOrder J] [Nonempty J] {F : J → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)

theorem diracBottOperator_familyLift (i : J) (x : F i) (ξ : C₀(DiracBase.{u}, Fock H))
    (y : DiracBase.{u}) :
    (show C₀(DiracBase.{u}, Fock H) from
        (diracBottOperator.{u,v} A hlinear hcocycle τ hc hτ (familyLift τ hc hτ i x)).val ξ) y =
      (τ i x).2 (openTime y.down.1) y.down.2 (ξ y) :=
  congrArg (fun T : Fock H →L[ℂ] Fock H => T (ξ y))
    (familyLift_value τ hc hτ i x (openTime y.down.1) y.down.2)

end Family

attribute [local irreducible] excitedSymbol

private theorem excitedLiftMatrix_cut {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (a : Time) (y : C₀(ℝ, CStarMatrix ι ι (Deformation.DeformationAlgebra E))) :
    Deformation.suspendedMatrixOperator (Y := ℝ) (I := ι) (Deformation.evaluationTime (E := E) a) (cutSuspended y) =
      timeCut a • Deformation.suspendedMatrixOperator (Y := ℝ) (I := ι) (Deformation.evaluationTime (E := E) a) y := by
  refine ZeroAtInftyContinuousMap.ext fun t => ?_
  have e : CStarMatrix.mapₙₐ (n := ι) (Deformation.evaluationTime (E := E) a) (Deformation.cutMatrix ι (y t)) =
      timeCut a • CStarMatrix.mapₙₐ (n := ι) (Deformation.evaluationTime (E := E) a) (y t) :=
    CStarMatrix.ext fun _ _ => rfl
  change Deformation.matrixOperatorEquiv (I := ι) (V := Deformation.L2 E)
      (CStarMatrix.mapₙₐ (n := ι) (Deformation.evaluationTime (E := E) a) (Deformation.cutMatrix ι (y t))) =
    timeCut a • Deformation.matrixOperatorEquiv (I := ι) (V := Deformation.L2 E)
      (CStarMatrix.mapₙₐ (n := ι) (Deformation.evaluationTime (E := E) a) (y t))
  rw [e, map_smul]

private theorem basicSection_cutStage_value (P : FiniteAffineStage H) (z : StageDeformation P)
    (a : Time) : (basicSection h P (cutCore P z)).2 a = timeCut a • fiberHom h P a z := by
  have hp : stagePositive P a (cutSuspended z) = timeCut a • stagePositive P a z :=
    excitedLiftMatrix_cut a z
  exact (basicSection_positive h P (cutCore P z) a).trans
    ((congrArg (stageEmbedding h P (positiveTime a)) hp).trans
      (map_smul (stageEmbedding h P (positiveTime a)) (timeCut a) (stagePositive P a z)))

private theorem basicSection_originCut_value (s : OpenTime) (g : C₀(ℝ, ℂ)) (r : ℝ) :
    (basicSection h (affineOriginStage H) (cutCore (affineOriginStage H) (originElement g))).2
        (openTime s) r =
      ((1 - (s : ℝ) : ℝ) : ℂ) • excitedSymbol h 1 s g r :=
  (congrArg (fun f : C₀(ℝ, Fock H →L[ℂ] Fock H) => f r)
    (basicSection_cutStage_value h (affineOriginStage H) (originElement g) (openTime s))).trans
    (congrArg (fun S : Fock H →L[ℂ] Fock H => timeCut (openTime s) • S)
      (excitedSymbol_one h s g r).symm)

theorem diracBottOperator_originSectionLift (hcompat : BasicCompatible h) (g : C₀(ℝ, ℂ)) :
    diracBottOperator.{u,v} A hlinear hcocycle (basicFamily h) (basicFamily_compact h)
        (isBasicFamily_basicFamily h hcompat) (originSectionLift h hcompat g) =
      excitedOperator.{u} h 1 g := by
  refine Subtype.ext (ContinuousLinearMap.ext fun ξ => ZeroAtInftyContinuousMap.ext fun y => ?_)
  have h₁ := diracBottOperator_familyLift A hlinear hcocycle (basicFamily h) (basicFamily_compact h)
    (isBasicFamily_basicFamily h hcompat) (originDomainStage h)
    (cutCore (originDomainStage h).val (originElement g)) ξ y
  exact h₁.trans ((congrArg (fun S : Fock H →L[ℂ] Fock H =>
      S ((show C₀(DiracBase.{u}, Fock H) from ξ) y))
    (basicSection_originCut_value h y.down.1 g y.down.2)).trans
      (excitedOperator_apply h 1 g ξ y).symm)

end Bost.Amenable.HigsonKasparov
