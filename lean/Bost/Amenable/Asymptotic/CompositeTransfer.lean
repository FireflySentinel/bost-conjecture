module

public import Bost.Amenable.Asymptotic.EtaClass
public import Bost.Amenable.Asymptotic.Composition

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

local notation "T" => Set.Ici (1 : ℝ)

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B : Obj.{u} ℂ G}
  {X X₀ : Type*} [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra X₀]
  {αX : IsometricAction ℂ G X} {αX₀ : IsometricAction ℂ G X₀}

local instance compositeTransferCompacts (E : HilbertObj B) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

theorem classes_eq_of_composites [αX₀.StronglyContinuous] (E E₀ : HilbertObj B)
    (α : AsymptoticMorphism αX E.compacts.alg.action)
    (α₀ : AsymptoticMorphism αX₀ E₀.compacts.alg.action)
    (sβ : AsymptoticMorphism A.alg.action αX) (sβ₀ : AsymptoticMorphism A.alg.action αX₀)
    (τ₀ : AsymptoticMorphism A.alg.action E₀.compacts.alg.action)
    (d : ℕ → A.alg.carrier) (hd : DenseRange d)
    (h₁ : ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
      ∀ (χ : AsymptoticMorphism A.alg.action E.compacts.alg.action)
        (χ₀ : AsymptoticMorphism A.alg.action E₀.compacts.alg.action),
        (∀ z : StarExpr, Tendsto (fun t =>
          χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
        (∀ z : StarExpr, Tendsto (fun t =>
          χ₀.map t (z.eval d) - α₀.map (r t) (sβ₀.map t (z.eval d))) atTop (𝓝 0)) →
          Quotient.mk (moduleHomotopySetoid A B) ⟨E, χ⟩ =
            Quotient.mk (moduleHomotopySetoid A B) ⟨E₀, χ₀⟩)
    (h₂ : ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
      ∀ χ₀ : AsymptoticMorphism A.alg.action E₀.compacts.alg.action,
        (∀ z : StarExpr, Tendsto (fun t =>
          χ₀.map t (z.eval d) - α₀.map (r t) (sβ₀.map t (z.eval d))) atTop (𝓝 0)) →
          Relation.EqvGen (fun a b => Nonempty (Homotopy a b)) χ₀ τ₀) :
    ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
      ∀ χ : AsymptoticMorphism A.alg.action E.compacts.alg.action,
        (∀ z : StarExpr, Tendsto (fun t =>
          χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
          Quotient.mk (moduleHomotopySetoid A B) ⟨E, χ⟩ =
            Quotient.mk (moduleHomotopySetoid A B) ⟨E₀, τ₀⟩ := by
  have : A.alg.action.StronglyContinuous := A.continuous
  have : E₀.compacts.alg.action.StronglyContinuous := E₀.compacts.continuous
  have : E₀.compacts.alg.action.PreservesStar := E₀.compacts.admissible.1
  have : SeparableSpace A.alg.carrier := A.admissible.2.2
  obtain ⟨r₁, hb₁, k₁⟩ := h₁
  obtain ⟨r₂, hb₂, k₂⟩ := h₂
  obtain ⟨r₃, hb₃, k₃⟩ := exists_composition_bounded sβ₀ α₀ d hd
  refine ⟨fun t => max (max (r₁ t) (r₂ t)) (r₃ t), (hb₁.max hb₂).max hb₃,
    fun r hr hle χ hχ => ?_⟩
  obtain ⟨χ₀, hχ₀⟩ := k₃ r hr fun t => (le_max_right _ _).trans (hle t)
  refine (k₁ r hr (fun t => (le_max_left _ _).trans ((le_max_left _ _).trans (hle t)))
    χ χ₀ hχ hχ₀).trans ?_
  exact E₀.classes_eq_of_eqvGen
    (k₂ r hr (fun t => (le_max_right _ _).trans ((le_max_left _ _).trans (hle t))) χ₀ hχ₀)

end Bost.Asymptotic
