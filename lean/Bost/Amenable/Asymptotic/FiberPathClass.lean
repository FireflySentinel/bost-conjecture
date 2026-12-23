module

public import Bost.Amenable.Asymptotic.FiberUnit
public import Bost.Amenable.Asymptotic.CompHom

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace ModuleFiber

variable {B : Obj.{u} ℂ G} {P : HilbertObj B.path} {t : I} {E : HilbertObj B}
  (F : ModuleFiber P t E)

local instance fiberPathClassCompacts : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

local instance fiberPathClassPathCompacts : NonUnitalCStarAlgebra P.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra P.compacts.alg

def morphism {D : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D] [StarRing D]
    {α : IsometricAction ℂ G D} (χ : AsymptoticMorphism α P.compacts.alg.action) :
    AsymptoticMorphism α E.compacts.alg.action :=
  AsymptoticMorphism.compHom (A := D) (B := P.compacts.alg.carrier)
    (C := E.compacts.alg.carrier) (α := α) (β := P.compacts.alg.action)
    (γ := E.compacts.alg.action) χ F.compactsHom F.compactsHom_equivariant

theorem classes_eq_of_path {A : Obj.{u} ℂ G} {P : HilbertObj B.path} {E₀ E₁ : HilbertObj B}
    (F₀ : ModuleFiber P 0 E₀) (F₁ : ModuleFiber P 1 E₁)
    (χ : AsymptoticMorphism A.alg.action P.compacts.alg.action) :
    Quotient.mk (moduleHomotopySetoid A B) ⟨E₀, F₀.morphism χ⟩ =
      Quotient.mk (moduleHomotopySetoid A B) ⟨E₁, F₁.morphism χ⟩ :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨
    { path := ⟨P, χ⟩
      start := F₀
      finish := F₁
      start_map := fun i a x => F₀.operatorHom_apply (show compact P.module from χ.map i a).val x
      finish_map := fun i a x =>
        F₁.operatorHom_apply (show compact P.module from χ.map i a).val x }⟩)

end ModuleFiber

end Bost.Asymptotic
