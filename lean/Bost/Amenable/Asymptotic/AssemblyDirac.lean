module

public import Bost.Amenable.Asymptotic.AssemblyDual
public import Bost.Amenable.HigsonKasparovTheorem85
public import Bost.Amenable.Asymptotic.OddProduct

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement Bost.Criterion.Universal
  ContinuousField
open Deformation (zeroFilter)

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle

local instance diracAssemblyCompacts {C : Obj.{u} ℂ G} (E : HilbertObj C) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

theorem exists_isIso_dual_product
    (hproper : IsProperMap (fun z : G × Center H => (centerAction H A z.1 z.2, z.2)))
    {Idx : Type*} [Preorder Idx] [IsDirectedOrder Idx] [Nonempty Idx] {F : Idx → Type w}
    [∀ i, NonUnitalCStarAlgebra (F i)]
    (fam : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
    (hc : ∀ i x t s, IsCompactOperator ((fam i x).2 t s)) (hbasic : IsBasicFamily fam)
    (hmotion : ∀ (g : G) i x, ∃ j y,
      hilbertAlgebraAction A g (diracSections fam hc i x).1 = (diracSections fam hc j y).1 ∧
      Tendsto (fun t => ‖fiberAction A t g ((diracSections fam hc i x).2 t) -
        (diracSections fam hc j y).2 t‖) zeroFilter (𝓝 0))
    (E₁ : HilbertObj (diracCoefficient.{u,v} G))
    (τ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1) E₁.compacts.alg.action)
    (hτ : ∀ α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
        (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.action,
      IsDiracMorphism A hlinear hcocycle fam hc hbasic α →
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
      IsIso (oddClass (Quotient.mk (oddHomotopySetoid (dualUnit.{u,v} G) (P))
          (dualDiracOddCycle A hlinear hcocycle)) ≫
        KK.suspClasses (oddClass (Quotient.mk
          (oddHomotopySetoid (P) (diracCoefficient.{u,v} G)) y))) := by
  obtain ⟨y, hQ, -, hnd, hη⟩ := exists_continuous_dirac_eta A hlinear hcocycle hproper fam hc hbasic
    hmotion
  obtain ⟨α, hα⟩ := exists_isDiracMorphism A hlinear hcocycle fam hc hbasic hmotion
  exact ⟨y, isIso_dual_product A hlinear hcocycle y hnd hQ (diracBottTarget A hlinear hcocycle)
    α (hη α hα) E₁ τ (hτ α hα)
    (fun S m n hS hm hM h => oddClass_comp_susp_oddClass (dualDiracOddCycle A hlinear hcocycle) y
      (ContinuousLinearEquiv.refl ℂ (HilbertAlgebra H))
      (selfIdentification_dualDirac A hlinear hcocycle) hnd hQ S m n hS hm hM h)
    hiso⟩

end Bost.Amenable.HigsonKasparov
