module

public import Bost.Amenable.Asymptotic.AssemblyDirac
public import Bost.Amenable.HigsonKasparovBasicMotion

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement Bost.Criterion.Universal
  ContinuousField
open Deformation (zeroFilter)

universe u v w

local instance basicAssemblyCompacts {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {C : Obj.{u} ℂ G} (E : HilbertObj C) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

theorem exists_isIso_dual_product_basic {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle)
    (hproper : IsProperMap (fun z : G × Center H => (centerAction H A z.1 z.2, z.2)))
    (h : CompactWeight H) (hA : h.Adapted A) (hcompat : BasicCompatible h)
    (E₁ : HilbertObj (diracCoefficient.{u,v} G))
    (τ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1) E₁.compacts.alg.action)
    (hτ : ∀ α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
        (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.action,
      IsDiracMorphism A hlinear hcocycle (basicFamily h) (basicFamily_compact h)
        (isBasicFamily_basicFamily h hcompat) α →
      ∀ sβ : AsymptoticMorphism (suspensionAction (suspensionAction
        (dualUnit.{u,v} G).alg.action 1) 1) (suspensionAction (hilbertAlgebraAction A) 1),
      IsSuspendedDualDirac A sβ →
      ∀ d : ℕ → Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier),
      DenseRange d → ∃ r₀ : Set.Ici (1 : ℝ) → ℝ, HasContinuousBound r₀ ∧
        ∀ r : Set.Ici (1 : ℝ) → Set.Ici (1 : ℝ), Continuous r → (∀ t, r₀ t ≤ r t) →
        ∀ χ : AsymptoticMorphism (suspensionAction (suspensionAction
          (dualUnit.{u,v} G).alg.action 1) 1)
          (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.action,
          (∀ z : StarExpr, Tendsto (fun t =>
            χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
            Quotient.mk (moduleHomotopySetoid
                (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G))
                ⟨diracBottTarget.{u,v} A hlinear hcocycle, χ⟩ =
              Quotient.mk (moduleHomotopySetoid
                (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G)) ⟨E₁, τ⟩)
    (hiso : IsIso (rhoTwo (Quotient.mk (moduleHomotopySetoid
      (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G))
        ⟨E₁, τ.precomp (reflectValues (dualUnit.{u,v} G).alg.carrier)
            (dualUnit.{u,v} G).susp.susp.alg.action (continuous_reflectValues _)
            fun _ _ => rfl⟩))) :
    ∃ y : OddCycle (hilbertAlgebraObject A hlinear hcocycle) (diracCoefficient.{u,v} G),
      IsIso (oddClass (Quotient.mk (oddHomotopySetoid (dualUnit.{u,v} G)
          (hilbertAlgebraObject A hlinear hcocycle))
          (dualDiracOddCycle A hlinear hcocycle)) ≫
        KK.suspClasses (oddClass (Quotient.mk
          (oddHomotopySetoid (hilbertAlgebraObject A hlinear hcocycle)
            (diracCoefficient.{u,v} G)) y))) :=
  exists_isIso_dual_product A hlinear hcocycle hproper (basicFamily h) (basicFamily_compact h)
    (isBasicFamily_basicFamily h hcompat) (motion_diracSections_basicFamily h A hA) E₁ τ hτ hiso

end Bost.Amenable.HigsonKasparov
