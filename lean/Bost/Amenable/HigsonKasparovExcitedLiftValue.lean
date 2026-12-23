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

attribute [local irreducible] excitedSymbol

theorem diracBottOperator_familyLift_eq.{u, v, w, z} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] {G : Type v} [Group G]
    [TopologicalSpace G] (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) {ι : Type w} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {F : ι → Type z} [∀ i, NonUnitalCStarAlgebra (F i)]
    (σ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
    (hc : ∀ i x t s, IsCompactOperator ((σ i x).2 t s)) (hσ : IsBasicFamily σ) (i : ι) (x : F i)
    (T : (diracHilbert.{u} H).adjointable) (V : DiracBase.{u} → (Fock H →L[ℂ] Fock H))
    (hT : ∀ (ξ : C₀(DiracBase.{u}, Fock H)) (y : DiracBase.{u}),
      (show C₀(DiracBase.{u}, Fock H) from T.val ξ) y = V y (ξ y))
    (hV : ∀ y : DiracBase.{u}, (σ i x).2 (openTime y.down.1) y.down.2 = V y) :
    diracBottOperator.{u,v} A hlinear hcocycle σ hc hσ (familyLift σ hc hσ i x) = T := by
  refine Subtype.ext (ContinuousLinearMap.ext fun ξ => ZeroAtInftyContinuousMap.ext fun y => ?_)
  have h₁ : (show C₀(DiracBase.{u}, Fock H) from
      (diracBottOperator.{u,v} A hlinear hcocycle σ hc hσ (familyLift σ hc hσ i x)).val ξ) y =
        (σ i x).2 (openTime y.down.1) y.down.2 ((show C₀(DiracBase.{u}, Fock H) from ξ) y) :=
    congrArg (fun S : Fock H →L[ℂ] Fock H => S ((show C₀(DiracBase.{u}, Fock H) from ξ) y))
      (familyLift_value σ hc hσ i x (openTime y.down.1) y.down.2)
  exact h₁.trans ((congrArg (fun S : Fock H →L[ℂ] Fock H =>
    S ((show C₀(DiracBase.{u}, Fock H) from ξ) y)) (hV y)).trans (hT ξ y).symm)

theorem basicSection_cutCore_value.{u} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] (h : CompactWeight H)
    (P : FiniteAffineStage H) (z : StageDeformation P) (a : Time) :
    (basicSection h P (cutCore P z)).2 a = timeCut a • fiberHom h P a z :=
  (basicSection_positive h P (cutCore P z) a).trans
    ((congrArg (stageEmbedding h P (positiveTime a)) (stagePositive_cutSuspended P a z)).trans
      (map_smul (stageEmbedding h P (positiveTime a)) (timeCut a) (stagePositive P a z)))

theorem basicSection_originCore_value.{u} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] (h : CompactWeight H)
    (s : OpenTime) (g : C₀(ℝ, ℂ)) (r : ℝ) :
    (basicSection h (affineOriginStage H) (originCoreElement g)).2 (openTime s) r =
      ((1 - (s : ℝ) : ℝ) : ℂ) • excitedSymbol h 1 s g r :=
  (congrArg (fun f : C₀(ℝ, Fock H →L[ℂ] Fock H) => f r)
    (basicSection_cutCore_value h (affineOriginStage H) (originElement g) (openTime s))).trans
    (congrArg (fun S : Fock H →L[ℂ] Fock H => timeCut (openTime s) • S)
      (excitedSymbol_one h s g r).symm)

theorem diracBottOperator_originLift_eq.{u, v} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] {G : Type v} [Group G]
    [TopologicalSpace G] (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (h : CompactWeight H) (hcompat : BasicCompatible h)
    (g : C₀(ℝ, ℂ)) :
    diracBottOperator.{u,v} A hlinear hcocycle (basicFamily h) (basicFamily_compact h)
        (isBasicFamily_basicFamily h hcompat) (originSectionLift h hcompat g) =
      excitedOperator.{u} h 1 g :=
  diracBottOperator_familyLift_eq A hlinear hcocycle (basicFamily h) (basicFamily_compact h)
    (isBasicFamily_basicFamily h hcompat) (originDomainStage h) (originCoreElement g)
    (excitedOperator.{u} h 1 g) (fun y => excitedFamily h 1 g y)
    (fun ξ y => excitedOperator_apply h 1 g ξ y)
    (fun y => ContinuousLinearMap.ext fun v =>
      congrArg (fun S : Fock H →L[ℂ] Fock H => S v)
        (basicSection_originCore_value h y.down.1 g y.down.2))

end Bost.Amenable.HigsonKasparov
