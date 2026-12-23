module

public import Bost.Amenable.Asymptotic.AssemblyLinear
public import Bost.Amenable.HigsonKasparovExcitedLiftValue
public import Bost.Amenable.HigsonKasparovExcitedHomotopyEnds
public import Bost.Amenable.HigsonKasparovOriginSectionQuotient

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement Bost.Criterion.Universal
  ContinuousField

universe u v

theorem eqvGen_transposition_basicFamily
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] (A : AffineData H G)
    (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)
    (h : CompactWeight H) (hA₀ : h.Adapted (scaleCocycle A 0))
    (α₀ : AsymptoticMorphism
      (suspensionAction (hilbertAlgebraAction (scaleCocycle A 0)) 1)
      (diracBottTarget.{u,v} (scaleCocycle A 0) hlinear
        (hcocycle.const_smul (0 : ℝ))).compacts.alg.action)
    (hα₀ : IsDiracMorphism (scaleCocycle A 0) hlinear (hcocycle.const_smul (0 : ℝ))
      (basicFamily h) (basicFamily_compact h)
      (isBasicFamily_basicFamily h (basicCompatible h)) α₀)
    (sβ₀ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1)
      (suspensionAction (hilbertAlgebraAction (scaleCocycle A 0)) 1))
    (hsβ₀ : IsSuspendedDualDirac (scaleCocycle A 0) sβ₀)
    (d : ℕ → Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier)) (hd : DenseRange d) :
    ∃ r₀ : Set.Ici (1 : ℝ) → ℝ, HasContinuousBound r₀ ∧
      ∀ r : Set.Ici (1 : ℝ) → Set.Ici (1 : ℝ), Continuous r → (∀ t, r₀ t ≤ r t) →
      ∀ χ₀ : AsymptoticMorphism (suspensionAction (suspensionAction
          (dualUnit.{u,v} G).alg.action 1) 1)
          (diracBottTarget.{u,v} (scaleCocycle A 0) hlinear
            (hcocycle.const_smul (0 : ℝ))).compacts.alg.action,
        (∀ z : StarExpr, Tendsto (fun t =>
          χ₀.map t (z.eval d) - α₀.map (r t) (sβ₀.map t (z.eval d))) atTop (𝓝 0)) →
          Relation.EqvGen (fun a b => Nonempty (Bost.Asymptotic.Homotopy a b)) χ₀
            (transposition.{u,v} (scaleCocycle A 0) hlinear (hcocycle.const_smul (0 : ℝ))
              (basicFamily h) (basicFamily_compact h)
              (isBasicFamily_basicFamily h (basicCompatible h))
              (motion_diracSections_basicFamily h (scaleCocycle A 0) hA₀)
              (scaleCocycle_zero_cocycle A)) :=
  exists_linear_composite_eqvGen_transposition.{u,v} (basicFamily h) (basicFamily_compact h)
    (isBasicFamily_basicFamily h (basicCompatible h)) (scaleCocycle A 0) hlinear
    (hcocycle.const_smul (0 : ℝ)) (scaleCocycle_zero_cocycle A) h
    (motion_diracSections_basicFamily h (scaleCocycle A 0) hA₀) hA₀ α₀ hα₀ sβ₀ hsβ₀
    (fun a => originSectionLift h (basicCompatible h)
      (innerSymbol (show C₀(openCube 1, ULift.{u} ℂ) from a)))
    (fun a => diracQuotient_originSectionLift.{u,v} h (basicCompatible h) (G := G) a)
    (fun a => diracBottOperator_originLift_eq.{u,v} (scaleCocycle A 0) hlinear
      (hcocycle.const_smul (0 : ℝ)) h (basicCompatible h)
      (innerSymbol (show C₀(openCube 1, ULift.{u} ℂ) from a))) d hd

end Bost.Amenable.HigsonKasparov
