module

public import Bost.Amenable.Asymptotic.CompositionHomotopyCycle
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

local instance compositionClassCompacts {C : Obj.{u} ℂ G} (E : HilbertObj C) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

theorem exists_composite_mk_eq
    (sβ : AsymptoticMorphism A'.alg.action A.alg.action) (c c' : ModuleCycle A B)
    (h : Quotient.mk (moduleHomotopySetoid A B) c = Quotient.mk (moduleHomotopySetoid A B) c')
    (d : ℕ → A'.alg.carrier) (hd : DenseRange d) :
    ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
      ∀ (χ : AsymptoticMorphism A'.alg.action c.target.compacts.alg.action)
        (χ' : AsymptoticMorphism A'.alg.action c'.target.compacts.alg.action),
        (∀ z : StarExpr, Tendsto (fun t =>
          χ.map t (z.eval d) - c.morphism.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
        (∀ z : StarExpr, Tendsto (fun t =>
          χ'.map t (z.eval d) - c'.morphism.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
          Quotient.mk (moduleHomotopySetoid A' B) ⟨c.target, χ⟩ =
            Quotient.mk (moduleHomotopySetoid A' B) ⟨c'.target, χ'⟩ := by
  have : A'.alg.action.StronglyContinuous := A'.continuous
  have : A.alg.action.StronglyContinuous := A.continuous
  have : A'.alg.action.PreservesStar := A'.admissible.1
  have : A.alg.action.PreservesStar := A.admissible.1
  have hK (c : ModuleCycle A B) : c.target.compacts.alg.action.StronglyContinuous ∧
      c.target.compacts.alg.action.PreservesStar :=
    ⟨c.target.compacts.continuous, c.target.compacts.admissible.1⟩
  have h' := Quotient.exact h
  clear h
  induction h' with
  | rel c c' hH => exact exists_composite_mk_eq_of_homotopy sβ c c' hH d hd
  | refl c => exact ⟨fun _ => 0, hasContinuousBound_zero, fun r _ _ χ χ' h h' => composite_mk_unique sβ c d hd r χ χ' h h'⟩
  | symm c c' _ ih =>
    obtain ⟨r₀, hb, hr₀⟩ := ih
    exact ⟨r₀, hb, fun r hr hr' χ χ' h h' => (hr₀ r hr hr' χ' χ h' h).symm⟩
  | trans c cm c' _ _ ih1 ih2 =>
    obtain ⟨r₁, hb1, h1⟩ := ih1
    obtain ⟨r₂, hb2, h2⟩ := ih2
    obtain ⟨rm, hbm, hm⟩ := exists_composite_cycle sβ cm d hd
    refine ⟨fun t => max (max (r₁ t) (r₂ t)) (rm t), (hb1.max hb2).max hbm,
      fun r hr hr' χ χ' h h' => ?_⟩
    obtain ⟨χm, hχm⟩ := hm r hr fun t => (le_max_right _ _).trans (hr' t)
    exact (h1 r hr (fun t => ((le_max_left _ _).trans (le_max_left _ _)).trans (hr' t)) χ χm h
      hχm).trans (h2 r hr (fun t => ((le_max_right _ _).trans (le_max_left _ _)).trans (hr' t)) χm
      χ' hχm h')

end Bost.Asymptotic
