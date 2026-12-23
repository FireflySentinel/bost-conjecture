module

public import Bost.Amenable.Asymptotic.CompositeEta
public import Bost.Amenable.Asymptotic.CompositionSuspension
public import Bost.Amenable.Asymptotic.EtaClass

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B : Obj.{u} ℂ G}

local instance compositeAlphaCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance compositeAlphaCompacts (E : HilbertObj B) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

theorem exists_composite_alpha_eq_evenEta (y : OddCycle A B)
    (hQ : y.operator ∈ contElems (multiplierAction y.target.module))
    (P : y.target.module.hilbert.adjointable)
    (hP : P ∈ contElems (multiplierAction y.target.module))
    (u : QuasicentralUnit A.alg.action y.representation {P})
    (hPr : ∀ a, y.representation a * P ∈ range y.representation)
    (hP2 : P * P - P ∈ range y.representation) (hPs : star P - P ∈ range y.representation)
    (hPg : ∀ g, multiplierAction y.target.module g P - P ∈ range y.representation)
    (φ₀ β : AsymptoticMorphism (suspensionAction (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1)
      A.alg.action)
    (hφ₀ : ∀ x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier, Tendsto (fun t =>
      y.representation (φ₀.map t x) -
        cfc (extendZero cubeCoordinate (unitSymbol x)) (y.representation (u.unit t)) * P)
      atTop (𝓝 0))
    (hβ : Relation.EqvGen (fun a b => Nonempty (Homotopy a b)) β φ₀)
    (sβ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) (suspensionAction A.alg.action 1))
    (hsβ : IsSuspensionOf β sβ)
    (α : AsymptoticMorphism (suspensionAction A.alg.action 1) y.target.compacts.alg.action)
    (hα : y.IsEta α) (m n : y.target.module.hilbert.adjointable)
    (hMN : ProductData (multiplierAction y.target.module)
      (fun x => x.val ∈ y.target.module.hilbert.compactOperators) m n P y.operator) :
    ∃ d : ℕ → Susp 1 (Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
      DenseRange d ∧ ∃ r₀ : Set.Ici (1 : ℝ) → ℝ, HasContinuousBound r₀ ∧
        ∀ r : Set.Ici (1 : ℝ) → Set.Ici (1 : ℝ),
        Continuous r → (∀ t, r₀ t ≤ r t) →
        ∀ χ : AsymptoticMorphism (suspensionAction (suspensionAction
          (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) y.target.compacts.alg.action,
          IsComposite sβ α d r χ →
          ∃ h₁ : ScalarFredholm y.target
              (m * (2 * P - 1) + Complex.I • (n * (2 * y.operator - 1))),
            Quotient.mk (moduleHomotopySetoid (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B)
                ⟨y.target, χ⟩ =
              evenEta (Obj.unit (G := G)) B
                (Quotient.mk (evenHomotopySetoid (Obj.unit (G := G)) B)
                  (scalarCycle y.target _ h₁)) := by
  have : y.target.compacts.alg.action.StronglyContinuous := y.target.compacts.continuous
  have : y.target.compacts.alg.action.PreservesStar := y.target.compacts.admissible.1
  have : A.alg.action.StronglyContinuous := A.continuous
  have : A.alg.action.PreservesStar := A.admissible.1
  let U₁ : Obj.{u} ℂ G := Obj.unit
  have : U₁.alg.action.StronglyContinuous := U₁.continuous
  have : U₁.alg.action.PreservesStar := U₁.admissible.1
  have : SeparableSpace U₁.alg.carrier := U₁.admissible.2.2
  have : SeparableSpace (Susp 1 U₁.alg.carrier) := U₁.susp.admissible.2.2
  obtain ⟨s₀, hs₀⟩ := exists_suspensionMorphism φ₀
  obtain ⟨ψ, hψ, d, hd, r₁, hb₁, hmain⟩ := exists_composite_eq_evenEta y hQ P hP u hPr hP2 hPs hPg
    φ₀ hφ₀ s₀ hs₀ m n hMN
  obtain ⟨r₂, hb₂, hleft⟩ := exists_composite_eqvGen_left β φ₀ hβ α sβ s₀ hsβ hs₀ d hd
  obtain ⟨r₃, hb₃, hright⟩ := exists_composite_eqvGen_right s₀ α ψ
    (y.eqvGen_of_isEta α ψ hα hψ) d hd
  obtain ⟨r₄, hb₄, hcomp⟩ := exists_composition_bounded s₀ α d hd
  refine ⟨d, hd, fun t => max (max (r₁ t) (r₂ t)) (max (r₃ t) (r₄ t)),
    (hb₁.max hb₂).max (hb₃.max hb₄), fun r hr hrt χ hχ => ?_⟩
  have h1 (t) : r₁ t ≤ r t := ((le_max_left _ _).trans (le_max_left _ _)).trans (hrt t)
  have h2 (t) : r₂ t ≤ r t := ((le_max_right _ _).trans (le_max_left _ _)).trans (hrt t)
  have h3 (t) : r₃ t ≤ r t := ((le_max_left _ _).trans (le_max_right _ _)).trans (hrt t)
  have h4 (t) : r₄ t ≤ r t := ((le_max_right _ _).trans (le_max_right _ _)).trans (hrt t)
  obtain ⟨χα, hχα⟩ := hcomp r hr h4
  obtain ⟨χψ, hχψ, h₁, hclass⟩ := hmain r hr h1
  refine ⟨h₁, Eq.trans ?_ hclass⟩
  exact y.target.classes_eq_of_eqvGen (A := U₁.susp.susp)
    (Relation.EqvGen.trans _ _ _ (hleft r hr h2 χ χα hχ hχα) (hright r hr h3 χα χψ hχα hχψ))

end Bost.Asymptotic
