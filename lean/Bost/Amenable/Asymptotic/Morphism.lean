module

public import Definitions.CrossedProduct.Basic
public import Definitions.Analytic.KasparovPathAction

@[expose] public section

noncomputable section
open Filter Topology
open scoped unitInterval

namespace Bost.Asymptotic

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B]
  [NonUnitalNormedRing C] [NormedSpace ℂ C] [StarRing C]

structure AsymptoticMorphism (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) where
  map : Set.Ici (1 : ℝ) → A → B
  bounded (a : A) : ∃ M : ℝ, ∀ t, ‖map t a‖ ≤ M
  continuous_time (a : A) : Continuous fun t => map t a
  equicontinuous_orbit : Equicontinuous fun (t : Set.Ici (1 : ℝ)) (p : G × A) => β p.1 (map t p.2)
  asymptotic_mul (a b : A) : Tendsto (fun t => map t (a * b) - map t a * map t b) atTop (𝓝 0)
  asymptotic_add (a b : A) : Tendsto (fun t => map t (a + b) - map t a - map t b) atTop (𝓝 0)
  asymptotic_smul (c : ℂ) (a : A) : Tendsto (fun t => map t (c • a) - c • map t a) atTop (𝓝 0)
  asymptotic_star (a : A) : Tendsto (fun t => map t (star a) - star (map t a)) atTop (𝓝 0)
  asymptotic_equivariant (g : G) (a : A) :
    Tendsto (fun t => map t (α g a) - β g (map t a)) atTop (𝓝 0)

variable {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

def AsymptoticEquivalent (φ ψ : AsymptoticMorphism α β) : Prop :=
  ∀ a, Tendsto (fun t => φ.map t a - ψ.map t a) atTop (𝓝 0)

structure Homotopy [CStarRing B] (φ ψ : AsymptoticMorphism α β) where
  path : AsymptoticMorphism α (Analytic.sectionAction (J := I) β)
  start (t : Set.Ici (1 : ℝ)) (a : A) : path.map t a 0 = φ.map t a
  finish (t : Set.Ici (1 : ℝ)) (a : A) : path.map t a 1 = ψ.map t a

def homotopySetoid [CStarRing B] (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) :
    Setoid (AsymptoticMorphism α β) where
  r := Relation.EqvGen fun φ ψ => Nonempty (Homotopy φ ψ)
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

abbrev HomotopyClasses [CStarRing B] (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) :=
  Quotient (homotopySetoid α β)

end Bost.Asymptotic
