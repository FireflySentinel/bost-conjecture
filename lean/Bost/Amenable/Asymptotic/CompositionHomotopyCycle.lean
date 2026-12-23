module

public import Bost.Amenable.Asymptotic.CompositionCycle
public import Bost.Amenable.Asymptotic.CompositionFiber
public import Bost.Amenable.Asymptotic.CompositionHomotopy
public import Bost.Amenable.Asymptotic.ConstantPath
public import Bost.Amenable.Asymptotic.FiberRestriction

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

local notation "T" => Set.Ici (1 : ℝ)

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A A' B : Obj.{u} ℂ G}

local instance compositionJoinCompacts {C : Obj.{u} ℂ G} (E : HilbertObj C) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem composite_mk_unique
    (sβ : AsymptoticMorphism A'.alg.action A.alg.action) (c : ModuleCycle A B)
    (d : ℕ → A'.alg.carrier) (hd : DenseRange d) (r : T → T)
    (χ χ' : AsymptoticMorphism A'.alg.action c.target.compacts.alg.action)
    (hχ : IsComposite sβ c.morphism d r χ) (hχ' : IsComposite sβ c.morphism d r χ') :
    Quotient.mk (moduleHomotopySetoid A' B) ⟨c.target, χ⟩ =
      Quotient.mk (moduleHomotopySetoid A' B) ⟨c.target, χ'⟩ := by
  have : A'.alg.action.StronglyContinuous := A'.continuous
  have : A'.alg.action.PreservesStar := A'.admissible.1
  have : c.target.compacts.alg.action.StronglyContinuous := c.target.compacts.continuous
  have : c.target.compacts.alg.action.PreservesStar := c.target.compacts.admissible.1
  refine c.target.classes_eq_of_eqvGen (A := A') (eqvGen_of_tendsto_dense χ χ' d hd fun n => ?_)
  have h := (hχ (.gen n)).sub (hχ' (.gen n))
  rw [sub_zero] at h
  exact h.congr fun t => sub_sub_sub_cancel_right _ _ _

theorem exists_composite_mk_eq_of_homotopy
    (sβ : AsymptoticMorphism A'.alg.action A.alg.action) (c c' : ModuleCycle A B)
    (hH : Nonempty (ModuleHomotopy c c')) (d : ℕ → A'.alg.carrier) (hd : DenseRange d) :
    ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
      ∀ (χ : AsymptoticMorphism A'.alg.action c.target.compacts.alg.action)
        (χ' : AsymptoticMorphism A'.alg.action c'.target.compacts.alg.action),
        IsComposite sβ c.morphism d r χ → IsComposite sβ c'.morphism d r χ' →
          Quotient.mk (moduleHomotopySetoid A' B) ⟨c.target, χ⟩ =
            Quotient.mk (moduleHomotopySetoid A' B) ⟨c'.target, χ'⟩ := by
  have : A'.alg.action.StronglyContinuous := A'.continuous
  have : A.alg.action.StronglyContinuous := A.continuous
  have : A'.alg.action.PreservesStar := A'.admissible.1
  have : A.alg.action.PreservesStar := A.admissible.1
  obtain ⟨H⟩ := hH
  obtain ⟨rX, hbX, hX⟩ := exists_composite_cycle sβ H.path d hd
  refine ⟨rX, hbX, fun r hr hrX χ χ' hχ hχ' => ?_⟩
  obtain ⟨X, hXc⟩ := hX r hr hrX
  obtain ⟨X₀, hX₀, h0⟩ := exists_composite_fiber sβ d r H.path.target H.path.morphism X hXc
    c.target 0 H.start c.morphism H.start_map
  obtain ⟨X₁, hX₁, h1⟩ := exists_composite_fiber sβ d r H.path.target H.path.morphism X hXc
    c'.target 1 H.finish c'.morphism H.finish_map
  refine (composite_mk_unique sβ c d hd r χ X₀ hχ hX₀).trans (Eq.trans ?_ (composite_mk_unique sβ c' d hd r X₁ χ' hX₁ hχ'))
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨
    { path := ⟨H.path.target, X⟩
      start := H.start
      finish := H.finish
      start_map := h0
      finish_map := h1 }⟩)

end Bost.Asymptotic
