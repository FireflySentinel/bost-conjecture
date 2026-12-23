module

public import Bost.KK.Realify.Cycle
public import Bost.KK.Complexify.ClassMap
public import Bost.MeyerNest.KKCone

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.Criterion

open KK KK.Complexify KK.Existence Analytic Statement MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

def complexificationHom (X : Obj.{u} ℝ G) : EquivHom X (Realify.obj (Complexify.obj X)) where
  toHom :=
    { toFun := (form X).ι
      map_smul' := fun r a => by
        change (form X).ι (r • a) = (r • (form X).ι a : (Complexify.obj X).alg.carrier)
        exact ((form X).ι_smul r a).trans (by rw [← algebraMap_smul ℂ r ((form X).ι a)]; rfl)
      map_zero' := map_zero (form X).ι
      map_add' := map_add (form X).ι
      map_mul' := map_mul (form X).ι
      map_star' := map_star (form X).ι }
  equivariant g a := (compat X g a).symm

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem complexification_triangle (X : Obj.{u} ℝ G) :
    (KKCone.coneClass (𝕜 := ℝ) (G := G)).mem (KKCone.tri (complexificationHom X)) :=
  ⟨_, ⟨_, _, _, rfl⟩, ⟨Stable.CTri.Iso.refl _⟩⟩

end Bost.Criterion
