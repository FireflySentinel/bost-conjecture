module

public import Bost.Amenable.Asymptotic.CompositeModule
public import Bost.Amenable.Asymptotic.Eta
public import Bost.Amenable.Asymptotic.CompositeClass

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B : Obj.{u} ℂ G}

local instance compositeFamiliesCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem OddCycle.exists_composite_families (y : OddCycle A B)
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
      (d : ℕ → Susp 1 (Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier))
      (r₀ : Set.Ici (1 : ℝ) → ℝ), DenseRange d ∧ HasContinuousBound r₀ ∧ ∀ r : Set.Ici (1 : ℝ) → Set.Ici (1 : ℝ),
        Continuous r → (∀ t, r₀ t ≤ r t) → Tendsto r atTop atTop ∧
        ∃ χ φ₁ : AsymptoticMorphism (suspensionAction (suspensionAction
            (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) y.target.compacts.alg.action,
          (∀ x : StarExpr, Tendsto (fun t =>
            χ.map t (x.eval d) - ψ.map (r t) (sφ.map t (x.eval d))) atTop (𝓝 0)) ∧
          Relation.EqvGen (fun a b => Nonempty (Homotopy a b)) χ φ₁ ∧
          ∃ w : QuasicentralUnit y.target.compacts.alg.action y.target.compactsInclusion
            (y.centralSet ∪ range (endpointSymbol (G := G) m P y.operator :
              Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier →
                y.target.module.hilbert.adjointable)),
          ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
            Tendsto (fun t => y.target.compactsInclusion
              (φ₁.map t (scalarCoefficientSection f x)) -
                cfc (extendZero cubeCoordinate f) (y.target.compactsInclusion (w.unit t)) *
                  endpointSymbol m P y.operator x) atTop (𝓝 0) := by
  have : y.target.compacts.alg.action.StronglyContinuous := y.target.compacts.continuous
  have : y.target.compacts.alg.action.PreservesStar := y.target.compacts.admissible.1
  have : SeparableSpace y.target.compacts.alg.carrier := y.target.compacts.admissible.2.2
  have hmem {x : y.target.module.hilbert.adjointable}
      (hx : x.val ∈ y.target.module.hilbert.compactOperators) :
      x ∈ range y.target.compactsInclusion := (y.target.mem_range_compactsInclusion x).mpr hx
  have hC : (fun x : y.target.module.hilbert.adjointable =>
      x.val ∈ y.target.module.hilbert.compactOperators) =
      fun x => x ∈ range y.target.compactsInclusion :=
    funext fun x => propext (y.target.mem_range_compactsInclusion x).symm
  have hMN' : ProductData (multiplierAction y.target.module)
      (fun x => x ∈ range y.target.compactsInclusion) m n P y.operator := hC ▸ hMN
  obtain ⟨v, ψ, d, r₀, hψ, hd, hb, hfam⟩ := exists_composite_families_module
    y.target.module.hilbert y.target.compacts.alg A (multiplierAction y.target.module)
    y.target.compactsInclusion y.target.compactsInclusion_injective
    y.target.exists_compactsInclusion_mul y.target.compactsInclusion_equivariant
    y.representation y.representation_equivariant hQ hP u hPr hP2 hPs hPg
    (fun a => hmem (y.compact_commutator a)) (fun a => hmem (y.compact_square a))
    (fun a => hmem (y.compact_adjoint a)) (fun g a => hmem (y.compact_translate g a))
    y.continuous_orbit_product y.product_mul_sub_mem
    (fun a b => by
      have h : y.representation (a + b) * y.operator - (y.representation a * y.operator +
          y.representation b * y.operator) = 0 := by
        rw [map_add, add_mul, sub_self]
      rw [h]
      exact ⟨0, map_zero _⟩)
    (fun c a => by
      have h : y.representation (c • a) * y.operator - c • (y.representation a * y.operator) =
          0 := by
        rw [map_smul, smul_mul_assoc, sub_self]
      rw [h]
      exact ⟨0, map_zero _⟩)
    y.product_star_sub_mem y.translate_product_sub_mem φ₀ hφ₀ sφ hsφ hMN' y.centralSet
    y.isSeparable_centralSet y.continuous_orbit_of_mem_centralSet
  exact ⟨ψ, ⟨v.restrict subset_union_left, hψ⟩, d, r₀, hd, hb, hfam⟩

end Bost.Asymptotic
