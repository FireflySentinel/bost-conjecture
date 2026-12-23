module

public import Bost.Amenable.Asymptotic.CompositeGeneric
public import Bost.Analytic.HilbertModuleComplete
public import Bost.KK.Object

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace Real
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK

universe u v

local notation "T" => Set.Ici (1 : ℝ)

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {C : Type*} [NonUnitalCStarAlgebra C] (N : HilbertModule ℂ C) (K : GAlgebra.{u} ℂ G)
  [K.action.StronglyContinuous] [K.action.PreservesStar] [SeparableSpace K.carrier]
  (A : Obj.{u} ℂ G)
  (αM : IsometricAction ℂ G N.adjointable) [αM.PreservesStar]
  (ι : K.carrier →⋆ₙₐ[ℂ] N.adjointable)

theorem exists_composite_families_module
    (hι : Function.Injective ι)
    (hideal : ∀ (x : N.adjointable) (k : K.carrier), ∃ k' : K.carrier, ι k' = x * ι k)
    (hιg : ∀ g k, ι (K.action g k) = αM g (ι k))
    (rep : A.alg.carrier →⋆ₙₐ[ℂ] N.adjointable)
    (hrepg : ∀ g a, αM g (rep a) = rep (A.alg.action g a)) {m n P Q : N.adjointable}
    (hQ : Q ∈ contElems αM) (hP : P ∈ contElems αM) (u : QuasicentralUnit A.alg.action rep {P})
    (hPr : ∀ a, rep a * P ∈ range rep) (hP2 : P * P - P ∈ range rep) (hPs : star P - P ∈ range rep)
    (hPg : ∀ g, αM g P - P ∈ range rep) (hQc : ∀ a, rep a * Q - Q * rep a ∈ range ι)
    (hQ2 : ∀ a, rep a * (Q * Q - Q) ∈ range ι) (hQs : ∀ a, rep a * (star Q - Q) ∈ range ι)
    (hQg : ∀ g a, rep a * (αM g Q - Q) ∈ range ι)
    (hsc : ∀ a, Continuous fun g : G => αM g (rep a * Q))
    (hsm : ∀ a b, rep (a * b) * Q - rep a * Q * (rep b * Q) ∈ range ι)
    (hsa : ∀ a b, rep (a + b) * Q - (rep a * Q + rep b * Q) ∈ range ι)
    (hss : ∀ (c : ℂ) a, rep (c • a) * Q - c • (rep a * Q) ∈ range ι)
    (hst : ∀ a, rep (star a) * Q - star (rep a * Q) ∈ range ι)
    (hsg : ∀ g a, αM g (rep a * Q) - rep (A.alg.action g a) * Q ∈ range ι)
    (φ₀ : AsymptoticMorphism (suspensionAction (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1)
      A.alg.action)
    (hφ₀ : ∀ x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier, Tendsto (fun t =>
      rep (φ₀.map t x) - cfc (extendZero cubeCoordinate (unitSymbol x)) (rep (u.unit t)) * P)
      atTop (𝓝 0))
    (sφ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) (suspensionAction A.alg.action 1))
    (hsφ : ∀ (f : Susp 1 (Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)),
      ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, ‖sφ.map t f x - φ₀.map t (f x)‖ < ε)
    (hMN : ProductData αM (fun x => x ∈ range ι) m n P Q)
    (S₁ : Set N.adjointable) (hS₁ : IsSeparable S₁) (hS₁c : ∀ x ∈ S₁, x ∈ contElems αM) :
    ∃ (v : QuasicentralUnit K.action ι (S₁ ∪ range (endpointSymbol (G := G) m P Q :
          Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier → N.adjointable)))
      (ψ : AsymptoticMorphism (suspensionAction A.alg.action 1) K.action)
      (d : ℕ → Susp 1 (Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)) (r₀ : T → ℝ),
      (∀ (f : C₀(openCube 1, ℂ)) (a : A.alg.carrier), Tendsto (fun t =>
        ι (ψ.map t (scalarCoefficientSection f a)) -
          cfc (extendZero cubeCoordinate f) (ι (v.unit t)) * (rep a * Q)) atTop (𝓝 0)) ∧
      DenseRange d ∧ HasContinuousBound r₀ ∧
      ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) → Tendsto r atTop atTop ∧
        ∃ (χ : AsymptoticMorphism (suspensionAction (suspensionAction
            (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) K.action)
          (Φ₁ : AsymptoticMorphism (suspensionAction (suspensionAction
            (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1)
            K.action),
          (∀ x : StarExpr, Tendsto (fun t =>
            χ.map t (x.eval d) - ψ.map (r t) (sφ.map t (x.eval d))) atTop (𝓝 0)) ∧
          Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) χ Φ₁ ∧
          ∃ w : QuasicentralUnit K.action ι (S₁ ∪ range (endpointSymbol (G := G) m P Q :
              Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier → N.adjointable)),
          ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
            Tendsto (fun t => ι (Φ₁.map t (scalarCoefficientSection f x)) -
              cfc (extendZero cubeCoordinate f) (ι (w.unit t)) * endpointSymbol m P Q x)
              atTop (𝓝 0) := by
  have : A.alg.action.StronglyContinuous := A.continuous
  have : A.alg.action.PreservesStar := A.admissible.1
  have : SeparableSpace A.alg.carrier := A.admissible.2.2
  exact exists_composite_families K.action αM ι hι hideal hιg A.alg.action rep hrepg hQ hP u
    hPr hP2 hPs hPg hQc hQ2 hQs hQg hsc hsm hsa hss hst hsg φ₀ hφ₀ sφ hsφ hMN S₁ hS₁ hS₁c

end Bost.Asymptotic
