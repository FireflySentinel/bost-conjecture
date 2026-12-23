module

public import Bost.Analytic.NonUnitalKFunctoriality
public import Bost.Analytic.KHomotopy
public import Bost.Analytic.CrossedInvolution
public import Bost.Analytic.Comparison

@[expose] public section

noncomputable section
open scoped Topology.Homotopy
open CategoryTheory WithLp

namespace Bost.Analytic

universe u v

structure BanachAlgebraObject (𝕜 : Type) [RCLike 𝕜] where
  A : Type v
  [normedRing : NonUnitalNormedRing A]
  [normedSpace : NormedSpace 𝕜 A]
  [scalarTower : IsScalarTower 𝕜 A A]
  [smulCommClass : SMulCommClass 𝕜 A A]
  [complete : CompleteSpace A]

attribute [instance] BanachAlgebraObject.normedRing BanachAlgebraObject.normedSpace
  BanachAlgebraObject.scalarTower BanachAlgebraObject.smulCommClass BanachAlgebraObject.complete

namespace BanachAlgebraObject

variable {𝕜 : Type} [RCLike 𝕜]

structure Hom (A B : BanachAlgebraObject 𝕜) where
  hom : A.A →ₙₐ[𝕜] B.A
  continuous : Continuous hom

@[ext] theorem Hom.ext {A B : BanachAlgebraObject 𝕜} {f g : Hom A B}
    (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  congr

instance : Category (BanachAlgebraObject 𝕜) where
  Hom A B := Hom A B
  id A := ⟨NonUnitalAlgHom.id 𝕜 A.A, continuous_id⟩
  comp f g := ⟨g.hom.comp f.hom, g.continuous.comp f.continuous⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def kFunctor (j : ℤ) : BanachAlgebraObject.{v} 𝕜 ⥤ AddCommGrpCat where
  obj A := AddCommGrpCat.of (NonUnitalK 𝕜 (I := A.A) j)
  map f := AddCommGrpCat.ofHom (nonUnitalKComparisonMap f.hom f.continuous j)
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro x
    exact DFunLike.congr_fun (nonUnitalKComparisonMap_id (A := A.A) j continuous_id) x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact DFunLike.congr_fun
      (nonUnitalKComparisonMap_comp j f.hom g.hom f.continuous g.continuous _) x

end BanachAlgebraObject

variable (𝕜 : Type) (G : Type u) [RCLike 𝕜] [Group G]

structure EquivariantCStarAlgebra where
  A : Type v
  [normedRing : NonUnitalNormedRing A]
  [starRing : StarRing A]
  [cstarRing : CStarRing A]
  [normedSpace : NormedSpace 𝕜 A]
  [scalarTower : IsScalarTower 𝕜 A A]
  [smulCommClass : SMulCommClass 𝕜 A A]
  [complete : CompleteSpace A]
  action : IsometricAction 𝕜 G A
  [action_star : action.PreservesStar]

attribute [instance] EquivariantCStarAlgebra.normedRing EquivariantCStarAlgebra.starRing
  EquivariantCStarAlgebra.cstarRing EquivariantCStarAlgebra.normedSpace
  EquivariantCStarAlgebra.scalarTower EquivariantCStarAlgebra.smulCommClass
  EquivariantCStarAlgebra.complete EquivariantCStarAlgebra.action_star

namespace EquivariantCStarAlgebra

variable {𝕜 G}

structure Hom (C D : EquivariantCStarAlgebra 𝕜 G) where
  hom : C.A →⋆ₙₐ[𝕜] D.A
  norm_le (a : C.A) : ‖hom a‖ ≤ ‖a‖
  equivariant (g : G) (a : C.A) : hom (C.action g a) = D.action g (hom a)

@[ext] theorem Hom.ext {C D : EquivariantCStarAlgebra 𝕜 G} {f g : Hom C D}
    (h : ∀ a, f.hom a = g.hom a) : f = g := by
  cases f
  cases g
  congr 1
  exact NonUnitalStarAlgHom.ext h

instance : Category (EquivariantCStarAlgebra 𝕜 G) where
  Hom C D := Hom C D
  id C := ⟨NonUnitalStarAlgHom.id 𝕜 C.A, fun _ => le_rfl, fun _ _ => rfl⟩
  comp f g :=
    ⟨g.hom.comp f.hom, fun a => (g.norm_le (f.hom a)).trans (f.norm_le a), fun g' a => by
      change g.hom (f.hom (_)) = _
      rw [f.equivariant, g.equivariant]
      rfl⟩
  id_comp f := Hom.ext fun _ => rfl
  comp_id f := Hom.ext fun _ => rfl
  assoc f g h := Hom.ext fun _ => rfl

variable {C D F : EquivariantCStarAlgebra 𝕜 G}

def crossedHom (f : C ⟶ D) : CrossedProduct C.action →ₙₐ[𝕜] CrossedProduct D.action :=
  CrossedProduct.mapCoefficients f.hom.toNonUnitalAlgHom f.norm_le f.equivariant

theorem continuous_crossedHom (f : C ⟶ D) : Continuous (crossedHom f) :=
  CrossedProduct.continuous_coefficientLinearMap f.hom.toNonUnitalAlgHom f.norm_le

@[simp] theorem crossedHom_apply (f : C ⟶ D) (x : CrossedProduct C.action) (g : G) :
    crossedHom f x g = f.hom (x g) := rfl

theorem crossedHom_star (f : C ⟶ D) (x : CrossedProduct C.action) :
    crossedHom f (star x) = star (crossedHom f x) := by
  apply CrossedProduct.ext
  intro g
  simp only [crossedHom_apply, CrossedProduct.star_apply, f.equivariant, map_star]

@[simp] theorem crossedHom_id (C : EquivariantCStarAlgebra 𝕜 G) :
    crossedHom (𝟙 C) = NonUnitalAlgHom.id 𝕜 _ := by
  apply NonUnitalAlgHom.ext
  intro x
  exact CrossedProduct.ext (fun _ => rfl)

theorem crossedHom_comp (f : C ⟶ D) (g : D ⟶ F) :
    crossedHom (f ≫ g) = (crossedHom g).comp (crossedHom f) := by
  apply NonUnitalAlgHom.ext
  intro x
  exact CrossedProduct.ext (fun _ => rfl)

def crossedFunctor : EquivariantCStarAlgebra.{u,v} 𝕜 G ⥤ BanachAlgebraObject 𝕜 where
  obj C :=
    { A := CrossedProduct C.action
      normedRing := inferInstance
      normedSpace := inferInstance
      scalarTower := inferInstance
      smulCommClass := inferInstance
      complete := inferInstance }
  map f := ⟨crossedHom f, continuous_crossedHom f⟩
  map_id C := BanachAlgebraObject.Hom.ext (crossedHom_id C)
  map_comp f g := BanachAlgebraObject.Hom.ext (crossedHom_comp f g)

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def crossedKFunctor (j : ℤ) : EquivariantCStarAlgebra.{u,v} 𝕜 G ⥤ AddCommGrpCat :=
  crossedFunctor ⋙ BanachAlgebraObject.kFunctor j

end EquivariantCStarAlgebra

end Bost.Analytic
