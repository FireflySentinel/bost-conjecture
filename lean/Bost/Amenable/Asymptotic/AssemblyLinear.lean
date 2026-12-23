module

public import Bost.Amenable.Asymptotic.AssemblyBasic
public import Bost.Amenable.Asymptotic.AssemblyLinearPath
public import Bost.Amenable.Asymptotic.RhoNatural
public import Bost.Amenable.Asymptotic.RhoIdentityIso
public import Bost.Amenable.HigsonKasparovDiracTau
public import Bost.Amenable.HigsonKasparovMotionData
public import Bost.Amenable.HigsonKasparovMotionAdapted
public import Bost.Amenable.HigsonKasparovBasicCompatible

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement Bost.Criterion.Universal
  ContinuousField
open Deformation (zeroFilter)

universe u v

attribute [local instance] linearAssemblyCompacts

theorem exists_isIso_dual_product_of_linear
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] (A : AffineData H G)
    (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)
    (hproper : IsProperMap (fun z : G × Center H => (centerAction H A z.1 z.2, z.2)))
    (K : CompactExhaustion G)
    (hzero : ∀ α₀ : AsymptoticMorphism
        (suspensionAction (hilbertAlgebraAction (scaleCocycle A 0)) 1)
        (diracBottTarget.{u,v} (scaleCocycle A 0) hlinear
          (hcocycle.const_smul (0 : ℝ))).compacts.alg.action,
      IsDiracMorphism (scaleCocycle A 0) hlinear (hcocycle.const_smul (0 : ℝ))
        (basicFamily (adaptedCompactWeight A hlinear hcocycle K))
        (basicFamily_compact (adaptedCompactWeight A hlinear hcocycle K))
        (isBasicFamily_basicFamily (adaptedCompactWeight A hlinear hcocycle K)
          (basicCompatible (adaptedCompactWeight A hlinear hcocycle K))) α₀ →
      ∀ sβ₀ : AsymptoticMorphism (suspensionAction (suspensionAction
        (dualUnit.{u,v} G).alg.action 1) 1)
        (suspensionAction (hilbertAlgebraAction (scaleCocycle A 0)) 1),
      IsSuspendedDualDirac (scaleCocycle A 0) sβ₀ →
      ∀ d : ℕ → Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier), DenseRange d →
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
                (basicFamily (adaptedCompactWeight A hlinear hcocycle K))
                (basicFamily_compact (adaptedCompactWeight A hlinear hcocycle K))
                (isBasicFamily_basicFamily (adaptedCompactWeight A hlinear hcocycle K)
          (basicCompatible (adaptedCompactWeight A hlinear hcocycle K)))
                (motion_diracSections_basicFamily (adaptedCompactWeight A hlinear hcocycle K)
                  (scaleCocycle A 0)
                  (adapted_scaleCocycle_zero A (adaptedCompactWeight A hlinear hcocycle K)
                    (adapted_adaptedCompactWeight A hlinear hcocycle K)))
                (scaleCocycle_zero_cocycle A))) :
    ∃ y : OddCycle (hilbertAlgebraObject A hlinear hcocycle) (diracCoefficient.{u,v} G),
      IsIso (oddClass (Quotient.mk (oddHomotopySetoid (dualUnit.{u,v} G) (hilbertAlgebraObject A hlinear hcocycle))
          (dualDiracOddCycle A hlinear hcocycle)) ≫
        KK.suspClasses (oddClass (Quotient.mk
          (oddHomotopySetoid (hilbertAlgebraObject A hlinear hcocycle) (diracCoefficient.{u,v} G)) y))) := by
  have hA : (adaptedCompactWeight A hlinear hcocycle K).Adapted A := adapted_adaptedCompactWeight A hlinear hcocycle K
  have hA₀ := adapted_scaleCocycle_zero A (adaptedCompactWeight A hlinear hcocycle K) hA
  have hcocycle₀ : Continuous (scaleCocycle A 0).cocycle := hcocycle.const_smul (0 : ℝ)
  have : (hilbertAlgebraAction (scaleCocycle A 0)).StronglyContinuous :=
    hilbertAlgebraAction_stronglyContinuous (scaleCocycle A 0) hlinear hcocycle₀
  have : (hilbertAlgebraAction (scaleCocycle A 0)).PreservesStar :=
    hilbertAlgebraAction_preservesStar (scaleCocycle A 0)
  obtain ⟨sβ₀, hsβ₀⟩ :=
    exists_suspensionMorphism (dualDiracPrecomposed.{u,v} (scaleCocycle A 0) hcocycle₀)
  have hbasic := isBasicFamily_basicFamily (adaptedCompactWeight A hlinear hcocycle K) (basicCompatible (adaptedCompactWeight A hlinear hcocycle K))
  have hmotion₀ := motion_diracSections_basicFamily (adaptedCompactWeight A hlinear hcocycle K) (scaleCocycle A 0) hA₀
  refine exists_isIso_dual_product_basic A hlinear hcocycle hproper (adaptedCompactWeight A hlinear hcocycle K) hA (basicCompatible (adaptedCompactWeight A hlinear hcocycle K))
    (diracBottTarget.{u,v} (scaleCocycle A 0) hlinear hcocycle₀)
    (transposition.{u,v} (scaleCocycle A 0) hlinear hcocycle₀ (basicFamily (adaptedCompactWeight A hlinear hcocycle K)) (basicFamily_compact (adaptedCompactWeight A hlinear hcocycle K))
      hbasic hmotion₀ (scaleCocycle_zero_cocycle A)) ?_
    (isIso_rhoTwo_transposition G (scaleCocycle A 0) hlinear hcocycle₀ (basicFamily (adaptedCompactWeight A hlinear hcocycle K))
      (basicFamily_compact (adaptedCompactWeight A hlinear hcocycle K)) hbasic hmotion₀ (scaleCocycle_zero_cocycle A)
      (isIso_rhoTwo_idCycle G))
  refine diracClass_eq_of_linear A hlinear hcocycle (scaleCocycle A 0) hlinear hcocycle₀
    (basicFamily (adaptedCompactWeight A hlinear hcocycle K))
    (basicFamily_compact (adaptedCompactWeight A hlinear hcocycle K)) hbasic
    (exists_isDiracMorphism (scaleCocycle A 0) hlinear hcocycle₀ (basicFamily (adaptedCompactWeight A hlinear hcocycle K))
      (basicFamily_compact (adaptedCompactWeight A hlinear hcocycle K)) hbasic hmotion₀) _ sβ₀
    (diracPath_of_weight A hlinear hcocycle (adaptedCompactWeight A hlinear hcocycle K) hA
      (basicCompatible (adaptedCompactWeight A hlinear hcocycle K))
      (continuous_graphLinear_adapted A hlinear hcocycle K)
      (continuous_graphCocycle_adapted A hlinear hcocycle K) sβ₀ hsβ₀)
    fun α₀ hα₀ d hd => hzero α₀ hα₀ sβ₀ hsβ₀ d hd

end Bost.Amenable.HigsonKasparov
