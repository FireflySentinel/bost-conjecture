module

public import Bost.Amenable.Asymptotic.CompositeFamilies
public import Bost.Amenable.Asymptotic.EndpointClass
public import Bost.Amenable.Asymptotic.EndpointEven
public import Bost.Amenable.Asymptotic.ProductCycle
public import Bost.Amenable.Asymptotic.CompositeClass
public import Bost.Amenable.Asymptotic.Eta

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace Real
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B : Obj.{u} ℂ G}

local instance compositeEtaCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩


theorem exists_composite_eq_evenEta (y : OddCycle A B)
    (hQ : y.operator ∈ contElems (multiplierAction y.target.module))
    (P : y.target.module.hilbert.adjointable)
    (hP : P ∈ contElems (multiplierAction y.target.module))
    (u : QuasicentralUnit A.alg.action y.representation {P})
    (hPr : ∀ a, y.representation a * P ∈ range y.representation)
    (hP2 : P * P - P ∈ range y.representation) (hPs : star P - P ∈ range y.representation)
    (hPg : ∀ g, multiplierAction y.target.module g P - P ∈ range y.representation)
    (φ₀ : AsymptoticMorphism (suspensionAction (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1)
      A.alg.action)
    (hφ₀ : ∀ x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier, Tendsto (fun t =>
      y.representation (φ₀.map t x) -
        cfc (extendZero cubeCoordinate (unitSymbol x)) (y.representation (u.unit t)) * P)
      atTop (𝓝 0))
    (sφ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) (suspensionAction A.alg.action 1))
    (hsφ : ∀ (f : Susp 1 (Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)),
      ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, ‖sφ.map t f x - φ₀.map t (f x)‖ < ε)
    (m n : y.target.module.hilbert.adjointable)
    (hMN : ProductData (multiplierAction y.target.module)
      (fun x => x.val ∈ y.target.module.hilbert.compactOperators) m n P y.operator) :
    ∃ (ψ : AsymptoticMorphism (suspensionAction A.alg.action 1) y.target.compacts.alg.action)
      (_ : y.IsEta ψ)
      (d : ℕ → Susp 1 (Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)),
      DenseRange d ∧ ∃ r₀ : Set.Ici (1 : ℝ) → ℝ, HasContinuousBound r₀ ∧
        ∀ r : Set.Ici (1 : ℝ) → Set.Ici (1 : ℝ),
        Continuous r → (∀ t, r₀ t ≤ r t) →
        ∃ χ : AsymptoticMorphism (suspensionAction (suspensionAction
          (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) y.target.compacts.alg.action,
          (∀ x : StarExpr, Tendsto (fun t =>
            χ.map t (x.eval d) - ψ.map (r t) (sφ.map t (x.eval d))) atTop (𝓝 0)) ∧
          ∃ h₁ : ScalarFredholm y.target
              (m * (2 * P - 1) + Complex.I • (n * (2 * y.operator - 1))),
            Quotient.mk (moduleHomotopySetoid (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B)
                ⟨y.target, χ⟩ =
              evenEta (Obj.unit (G := G)) B
                (Quotient.mk (evenHomotopySetoid (Obj.unit (G := G)) B)
                  (scalarCycle y.target _ h₁)) := by
  obtain ⟨ψ, hψ, d, r₀, hd, hb, hfam⟩ := y.exists_composite_families hQ P hP u hPr hP2 hPs hPg
    φ₀ hφ₀ sφ hsφ m n hMN
  refine ⟨ψ, hψ, d, hd, r₀, hb, fun r hr hrt => ?_⟩
  obtain ⟨-, χ, φ₁, hχ, H, w, hφ⟩ := hfam r hr hrt
  refine ⟨χ, hχ, ?_⟩
  exact exists_mk_eq_evenEta_of_endpoint y.target m n P y.operator y.centralSet hMN χ φ₁ H w hφ

end Bost.Asymptotic
