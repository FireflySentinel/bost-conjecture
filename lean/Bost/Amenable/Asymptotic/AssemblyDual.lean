module

public import Bost.Amenable.Asymptotic.AssemblyDualSource
public import Bost.Amenable.Asymptotic.AssemblyFinal
public import Bost.Amenable.HigsonKasparovDiracComposite

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement Bost.Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)

local instance factDualAssembly : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) :=
  ⟨hilbertAlgebra_isCStar⟩

local instance dualAssemblyCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance dualAssemblyStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

local instance dualAssemblyCompacts {C : Obj.{u} ℂ G} (E : HilbertObj C) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

omit [CompleteSpace H] in
theorem isIso_dual_product
    (y : OddCycle (hilbertAlgebraObject A hlinear hcocycle) (diracCoefficient.{u,v} G))
    (hnd : Dense (Submodule.span ℂ (range fun p : HilbertAlgebra H ×
      y.target.module.hilbert.V => (y.representation p.1).val p.2) :
        Set y.target.module.hilbert.V))
    (hQ : y.operator ∈ contElems (multiplierAction y.target.module))
    (E₀ : HilbertObj (diracCoefficient.{u,v} G))
    (α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
      E₀.compacts.alg.action)
    (hα : oddEta (P) (diracCoefficient.{u,v} G)
        (Quotient.mk (oddHomotopySetoid (P) (diracCoefficient.{u,v} G)) y) =
      Quotient.mk (moduleHomotopySetoid (P).susp (diracCoefficient.{u,v} G)) ⟨E₀, α⟩)
    (E₁ : HilbertObj (diracCoefficient.{u,v} G))
    (τ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1) E₁.compacts.alg.action)
    (hτ : ∀ sβ : AsymptoticMorphism (suspensionAction (suspensionAction
        (dualUnit.{u,v} G).alg.action 1) 1) (suspensionAction (hilbertAlgebraAction A) 1),
      IsSuspendedDualDirac A sβ →
      ∀ d : ℕ → Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier),
      DenseRange d → ∃ r₀ : Set.Ici (1 : ℝ) → ℝ, HasContinuousBound r₀ ∧
        ∀ r : Set.Ici (1 : ℝ) → Set.Ici (1 : ℝ), Continuous r → (∀ t, r₀ t ≤ r t) →
        ∀ χ : AsymptoticMorphism (suspensionAction (suspensionAction
          (dualUnit.{u,v} G).alg.action 1) 1) E₀.compacts.alg.action,
          (∀ z : StarExpr, Tendsto (fun t =>
            χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
            Quotient.mk (moduleHomotopySetoid
                (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G)) ⟨E₀, χ⟩ =
              Quotient.mk (moduleHomotopySetoid
                (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G)) ⟨E₁, τ⟩)
    (hproduct : ∀ (S m n : y.target.module.hilbert.adjointable),
      Lifts y.target y.representation (dualDiracOddCycle A hlinear hcocycle)
        (ContinuousLinearEquiv.refl ℂ (HilbertAlgebra H))
        (dualDiracOddCycle A hlinear hcocycle).operator S →
      ProductData (multiplierAction y.target.module)
        (fun x => x.val ∈ y.target.module.hilbert.compactOperators) m n S y.operator →
      (∀ a, (m * y.representation a).val ∈ y.target.module.hilbert.compactOperators) →
      ∀ h : ScalarFredholm y.target
          (m * (2 * S - 1) + Complex.I • (n * (2 * y.operator - 1))),
        oddClass (Quotient.mk (oddHomotopySetoid (dualUnit.{u,v} G) (P))
            (dualDiracOddCycle A hlinear hcocycle)) ≫
            KK.suspClasses (oddClass (Quotient.mk
              (oddHomotopySetoid (P) (diracCoefficient.{u,v} G)) y)) =
          cls (weightCycle y.target _ h.adjoint).suspensionCycle)
    (hiso : IsIso (rhoTwo (Quotient.mk (moduleHomotopySetoid
      (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G))
        ⟨E₁, τ.precomp (reflectValues (dualUnit.{u,v} G).alg.carrier)
          (dualUnit.{u,v} G).susp.susp.alg.action (continuous_reflectValues _)
          fun _ _ => rfl⟩))) :
    IsIso (oddClass (Quotient.mk (oddHomotopySetoid (dualUnit.{u,v} G) (P))
        (dualDiracOddCycle A hlinear hcocycle)) ≫
      KK.suspClasses (oddClass (Quotient.mk
        (oddHomotopySetoid (P) (diracCoefficient.{u,v} G)) y))) := by
  have : (P).alg.action.PreservesStar := hilbertAlgebraAction_preservesStar A
  have : (hilbertAlgebraAction A).StronglyContinuous :=
    hilbertAlgebraAction_stronglyContinuous A hlinear hcocycle
  obtain ⟨u, φ₀, hφ₀, hβ⟩ := exists_dualSource_units A hlinear hcocycle
  obtain ⟨sβ, hsβ⟩ := exists_suspensionMorphism (dualDiracPrecomposed.{u,v} A hcocycle)
  obtain ⟨c, hc⟩ := exists_bottProjection_square A hlinear hcocycle
  exact isIso_product_of_classes (A := P) (B := diracCoefficient.{u,v} G)
    (dualDiracOddCycle A hlinear hcocycle) y
    (ContinuousLinearEquiv.refl ℂ (HilbertAlgebra H)) hnd hQ (bottProjection (H := H))
    (fun _ => rfl) bottProjection_selfAdjoint.star_eq ⟨c, hc⟩
    (exists_translate_bottProjection A hlinear hcocycle)
    (continuous_translate_bottProjection A hlinear hcocycle) u φ₀
    (dualDiracPrecomposed A hcocycle) hφ₀ hβ sβ hsβ E₀ α hα E₁ τ (hτ sβ hsβ) hproduct hiso

end Bost.Amenable.HigsonKasparov
