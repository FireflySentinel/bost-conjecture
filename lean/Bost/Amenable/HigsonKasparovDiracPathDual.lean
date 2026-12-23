module

public import Bost.Amenable.HigsonKasparovDiracPathPoint

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped unitInterval ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle)

omit [CompleteSpace H] [SeparableSpace H] in
theorem exists_suspendedDualDiracFamily :
    ∃ β : AsymptoticMorphism
        (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
        (suspensionAction (homotopyAction A hlinear hcocycle) 1),
      ∀ (f : Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier)), ∀ ε > (0 : ℝ), ∀ᶠ t in atTop,
        ∀ x, ‖β.map t f x - ContinuousMap.const I
          (dualDiracMorphism H t (pullHom (downSections (f x))))‖ < ε := by
  have : (dualUnit.{u,v} G).alg.action.StronglyContinuous := (dualUnit.{u,v} G).continuous
  have : (homotopyAction A hlinear hcocycle).StronglyContinuous :=
    homotopyAction_stronglyContinuous A hlinear hcocycle
  have : (homotopyAction A hlinear hcocycle).PreservesStar :=
    homotopyAction_preservesStar A hlinear hcocycle
  exact exists_suspensionMorphism
    ((dualDiracHomotopyAsymptotic A hlinear hcocycle).precompose (pullHom.comp downSections)
      (α' := suspensionAction (dualUnit.{u,v} G).alg.action 1)
      fun _ _ => congrArg (pullHom.comp downSections) (ZeroAtInftyContinuousMap.ext fun _ => rfl))

omit [CompleteSpace H] [LocallyCompactSpace G] [T2Space G] [SeparableSpace H] in
theorem isSuspendedDualDirac_compHom
    (β : AsymptoticMorphism
      (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
      (suspensionAction (homotopyAction A hlinear hcocycle) 1))
    (hβ : ∀ (f : Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier)), ∀ ε > (0 : ℝ),
      ∀ᶠ t in atTop, ∀ x, ‖β.map t f x - ContinuousMap.const I
        (dualDiracMorphism H t (pullHom (downSections (f x))))‖ < ε)
    (s : I) (S : AffineData H G)
    (he : ∀ (g : G) (f : Susp 1 C(I, HilbertAlgebra H)),
      suspendedPointEvaluation (HilbertAlgebra H) s
          (suspensionAction (homotopyAction A hlinear hcocycle) 1 g f) =
        suspensionAction (hilbertAlgebraAction S) 1 g
          (suspendedPointEvaluation (HilbertAlgebra H) s f)) :
    IsSuspendedDualDirac S
      (AsymptoticMorphism.compHom (B := Susp 1 C(I, HilbertAlgebra H))
        (C := Susp 1 (HilbertAlgebra H))
        (β := suspensionAction (homotopyAction A hlinear hcocycle) 1)
        (γ := suspensionAction (hilbertAlgebraAction S) 1) β
        (suspendedPointEvaluation (HilbertAlgebra H) s) he) := by
  intro f ε hε
  filter_upwards [hβ f ε hε] with t ht x
  refine lt_of_le_of_lt ?_ (ht x)
  exact ContinuousMap.norm_coe_le_norm (β.map t f x - ContinuousMap.const I
    (dualDiracMorphism H t (pullHom (downSections (f x))))) s

end Bost.Amenable.HigsonKasparov
