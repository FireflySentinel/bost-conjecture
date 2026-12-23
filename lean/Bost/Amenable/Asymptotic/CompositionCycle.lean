module

public import Bost.Amenable.Asymptotic.CompositionHomotopy
public import Bost.Amenable.Asymptotic.Class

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

local instance compositionClassesCompacts {C : Obj.{u} ℂ G} (E : HilbertObj C) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

theorem exists_composite_cycle {C : Obj.{u} ℂ G}
    (sβ : AsymptoticMorphism A'.alg.action A.alg.action) (c : ModuleCycle A C)
    (d : ℕ → A'.alg.carrier) (hd : DenseRange d) :
    ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
      ∃ χ : AsymptoticMorphism A'.alg.action c.target.compacts.alg.action,
        IsComposite sβ c.morphism d r χ := by
  have : A'.alg.action.StronglyContinuous := A'.continuous
  have : A.alg.action.StronglyContinuous := A.continuous
  have : c.target.compacts.alg.action.StronglyContinuous := c.target.compacts.continuous
  have : c.target.compacts.alg.action.PreservesStar := c.target.compacts.admissible.1
  exact exists_composition_bounded sβ c.morphism d hd

end Bost.Asymptotic
