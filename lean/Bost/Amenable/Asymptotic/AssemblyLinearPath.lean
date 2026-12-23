module

public import Bost.Amenable.HigsonKasparovDiracPathClass
public import Bost.Amenable.HigsonKasparovMotionData
public import Bost.Amenable.HigsonKasparovBasicMotion

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement Bost.Criterion.Universal
  ContinuousField
open Deformation (zeroFilter)

universe u v

local instance linearAssemblyCompacts {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {C : Obj.{u} ℂ G} (E : HilbertObj C) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

section

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [CompleteSpace H] [SeparableSpace H] in
theorem scaleCocycle_zero_cocycle (g : G) : (scaleCocycle A 0).cocycle g = 0 :=
  zero_smul ℝ (A.cocycle g)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [SeparableSpace H] in
theorem adapted_scaleCocycle_zero (h : CompactWeight H) (hA : h.Adapted A) :
    h.Adapted (scaleCocycle A 0) :=
  ⟨hA.linear_mem, fun g => by
    rw [scaleCocycle_zero_cocycle]
    exact h.domain.zero_mem, hA.bounded⟩

end

theorem diracPath_of_weight
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] (A : AffineData H G)
    (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)
    (h : CompactWeight H) (hA : h.Adapted A) (hcompat : BasicCompatible h)
    (hgl : Continuous fun p : G × H => graphLinear hA p.1 p.2)
    (hgc : Continuous (graphCocycle hA))
    (sβ₀ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1)
      (suspensionAction (hilbertAlgebraAction (scaleCocycle A 0)) 1))
    (hsβ₀ : IsSuspendedDualDirac (scaleCocycle A 0) sβ₀) :
    ∀ α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
        (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.action,
      IsDiracMorphism A hlinear hcocycle (basicFamily h) (basicFamily_compact h)
        (isBasicFamily_basicFamily h hcompat) α →
      ∀ α₀ : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction (scaleCocycle A 0)) 1)
        (diracBottTarget.{u,v} (scaleCocycle A 0) hlinear (hcocycle.const_smul (0 : ℝ))).compacts.alg.action,
      IsDiracMorphism (scaleCocycle A 0) hlinear (hcocycle.const_smul (0 : ℝ)) (basicFamily h) (basicFamily_compact h)
        (isBasicFamily_basicFamily h hcompat) α₀ →
      ∀ sβ : AsymptoticMorphism (suspensionAction (suspensionAction
        (dualUnit.{u,v} G).alg.action 1) 1) (suspensionAction (hilbertAlgebraAction A) 1),
      IsSuspendedDualDirac A sβ →
      ∀ d : ℕ → Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier), DenseRange d →
      ∃ r₀ : Set.Ici (1 : ℝ) → ℝ, HasContinuousBound r₀ ∧ ∀ r : Set.Ici (1 : ℝ) → Set.Ici (1 : ℝ), Continuous r → (∀ t, r₀ t ≤ r t) →
        ∀ (χ : AsymptoticMorphism (suspensionAction (suspensionAction
            (dualUnit.{u,v} G).alg.action 1) 1)
            (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.action)
          (χ₀ : AsymptoticMorphism (suspensionAction (suspensionAction
            (dualUnit.{u,v} G).alg.action 1) 1)
            (diracBottTarget.{u,v} (scaleCocycle A 0) hlinear (hcocycle.const_smul (0 : ℝ))).compacts.alg.action),
          (∀ z : StarExpr, Tendsto (fun t =>
            χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
          (∀ z : StarExpr, Tendsto (fun t =>
            χ₀.map t (z.eval d) - α₀.map (r t) (sβ₀.map t (z.eval d))) atTop (𝓝 0)) →
            Quotient.mk (moduleHomotopySetoid
                (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G))
                ⟨diracBottTarget.{u,v} A hlinear hcocycle, χ⟩ =
              Quotient.mk (moduleHomotopySetoid
                (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G))
                ⟨diracBottTarget.{u,v} (scaleCocycle A 0) hlinear (hcocycle.const_smul (0 : ℝ)), χ₀⟩ := by
  intro α hα α₀ hα₀ sβ hsβ d hd
  have hcocycle₀ : Continuous (scaleCocycle A 0).cocycle := hcocycle.const_smul (0 : ℝ)
  have := graphMotionTopologicalGroup hA hgl
  have : BaireSpace (GraphMotion hA) := baireSpace_graphMotion hA
  have hμ : Continuous fun q : I × G => graphLift hA q.1.val q.2 := continuous_graphLift hA hgc
  exact exists_diracPathClass (basicFamily h) (basicFamily_compact h)
    (isBasicFamily_basicFamily h hcompat) (graphData hA)
    (continuous_graphData_linear hA hlinear) (continuous_graphData_cocycle hA)
    (fun s => graphLift hA s.val) hμ
    (fun p i x => motion_diracSections_basicFamily h (graphData hA) (adapted_graphData hA) p i x)
    A hlinear hcocycle (fun s g => graphData_linear_graphLift hA s.val g)
    (fun s g => graphData_cocycle_graphLift hA s.val g) (scaleCocycle A 0) hlinear hcocycle₀
    (fun _ => rfl) (scaleCocycle_zero_cocycle A) α hα α₀ hα₀ sβ hsβ sβ₀ hsβ₀ d hd

end Bost.Amenable.HigsonKasparov
