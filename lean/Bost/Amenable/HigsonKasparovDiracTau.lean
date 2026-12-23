module

public import Bost.Amenable.HigsonKasparovDiracComposite
public import Bost.Amenable.Asymptotic.CompositeTransfer

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped unitInterval ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField
open Deformation (Time zeroFilter)

universe u v

local notation "T" => Set.Ici (1 : ℝ)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle)
  (A₀ : AffineData H G) (hlinear₀ : ∀ x, Continuous fun g => A₀.linear g x)
  (hcocycle₀ : Continuous A₀.cocycle)
  {Idx : Type*} [Preorder Idx] [IsDirectedOrder Idx] [Nonempty Idx] {F : Idx → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (fam : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H)
    (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((fam i x).2 t s))
  (hfam : IsBasicFamily fam)

local instance diracTauCompacts {C : Obj.{u} ℂ G} (E : HilbertObj C) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

theorem diracClass_eq_of_linear
    (hex : ∃ α₀ : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A₀) 1)
      (diracBottTarget.{u,v} A₀ hlinear₀ hcocycle₀).compacts.alg.action,
      IsDiracMorphism A₀ hlinear₀ hcocycle₀ fam hc hfam α₀)
    (τ₀ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1)
      (diracBottTarget.{u,v} A₀ hlinear₀ hcocycle₀).compacts.alg.action)
    (sβ₀ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1) (suspensionAction (hilbertAlgebraAction A₀) 1))
    (hpath : ∀ α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
        (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.action,
      IsDiracMorphism A hlinear hcocycle fam hc hfam α →
      ∀ α₀ : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A₀) 1)
        (diracBottTarget.{u,v} A₀ hlinear₀ hcocycle₀).compacts.alg.action,
      IsDiracMorphism A₀ hlinear₀ hcocycle₀ fam hc hfam α₀ →
      ∀ sβ : AsymptoticMorphism (suspensionAction (suspensionAction
        (dualUnit.{u,v} G).alg.action 1) 1) (suspensionAction (hilbertAlgebraAction A) 1),
      IsSuspendedDualDirac A sβ →
      ∀ d : ℕ → Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier), DenseRange d →
      ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
        ∀ (χ : AsymptoticMorphism (suspensionAction (suspensionAction
            (dualUnit.{u,v} G).alg.action 1) 1)
            (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.action)
          (χ₀ : AsymptoticMorphism (suspensionAction (suspensionAction
            (dualUnit.{u,v} G).alg.action 1) 1)
            (diracBottTarget.{u,v} A₀ hlinear₀ hcocycle₀).compacts.alg.action),
          (∀ z : StarExpr, Tendsto (fun t =>
            χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
          (∀ z : StarExpr, Tendsto (fun t =>
            χ₀.map t (z.eval d) - α₀.map (r t) (sβ₀.map t (z.eval d))) atTop (𝓝 0)) →
            Quotient.mk (moduleHomotopySetoid
                (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G))
                ⟨diracBottTarget.{u,v} A hlinear hcocycle, χ⟩ =
              Quotient.mk (moduleHomotopySetoid
                (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G))
                ⟨diracBottTarget.{u,v} A₀ hlinear₀ hcocycle₀, χ₀⟩)
    (hzero : ∀ α₀ : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A₀) 1)
        (diracBottTarget.{u,v} A₀ hlinear₀ hcocycle₀).compacts.alg.action,
      IsDiracMorphism A₀ hlinear₀ hcocycle₀ fam hc hfam α₀ →
      ∀ d : ℕ → Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier), DenseRange d →
      ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
        ∀ χ₀ : AsymptoticMorphism (suspensionAction (suspensionAction
            (dualUnit.{u,v} G).alg.action 1) 1)
            (diracBottTarget.{u,v} A₀ hlinear₀ hcocycle₀).compacts.alg.action,
          (∀ z : StarExpr, Tendsto (fun t =>
            χ₀.map t (z.eval d) - α₀.map (r t) (sβ₀.map t (z.eval d))) atTop (𝓝 0)) →
            Relation.EqvGen (fun a b => Nonempty (Bost.Asymptotic.Homotopy a b)) χ₀ τ₀) :
    ∀ α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
        (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.action,
      IsDiracMorphism A hlinear hcocycle fam hc hfam α →
      ∀ sβ : AsymptoticMorphism (suspensionAction (suspensionAction
        (dualUnit.{u,v} G).alg.action 1) 1) (suspensionAction (hilbertAlgebraAction A) 1),
      IsSuspendedDualDirac A sβ →
      ∀ d : ℕ → Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier), DenseRange d →
      ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
        ∀ χ : AsymptoticMorphism (suspensionAction (suspensionAction
          (dualUnit.{u,v} G).alg.action 1) 1)
          (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.action,
          (∀ z : StarExpr, Tendsto (fun t =>
            χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
            Quotient.mk (moduleHomotopySetoid
                (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G))
                ⟨diracBottTarget.{u,v} A hlinear hcocycle, χ⟩ =
              Quotient.mk (moduleHomotopySetoid
                (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G))
                ⟨diracBottTarget.{u,v} A₀ hlinear₀ hcocycle₀, τ₀⟩ := by
  intro α hα sβ hsβ d hd
  obtain ⟨α₀, hα₀⟩ := hex
  have : (hilbertAlgebraAction A₀).StronglyContinuous :=
    hilbertAlgebraAction_stronglyContinuous A₀ hlinear₀ hcocycle₀
  exact classes_eq_of_composites (A := (dualUnit.{u,v} G).susp.susp)
    (B := diracCoefficient.{u,v} G) (diracBottTarget.{u,v} A hlinear hcocycle)
    (diracBottTarget.{u,v} A₀ hlinear₀ hcocycle₀) α α₀ sβ sβ₀ τ₀ d hd
    (hpath α hα α₀ hα₀ sβ hsβ d hd) (hzero α₀ hα₀ d hd)

end Bost.Amenable.HigsonKasparov
