module

public import Bost.KK.External.CategoryRight
public import Bost.KK.External.CategoryLeft
public import Bost.KK.Descent.Factorization
public import Bost.LocallyCompact.KasparovCycleEquiv

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Bost.Analytic Bost.Statement

namespace Bost.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]


theorem tensorClassMap_comp (D : Obj.{u} ℂ G) {X Y Z : Obj.{u} ℂ G} (a : X ⟶ Y) (b : Y ⟶ Z) :
    tensorClassMap D (a ≫ b) = tensorClassMap D a ≫ tensorClassMap D b := by
  obtain ⟨s⟩ := nonempty_skandalisFactorization a
  have hr : tensorClassMap D s.inv ≫ ofHom (Obj.tensorRightHom D s.θ) = 𝟙 (X.tensor D) := by
    rw [← tensorClassMap_right, s.inv_hom,tensorClassMap_id]
  have hl : ofHom (Obj.tensorRightHom D s.θ) ≫ tensorClassMap D a = ofHom (Obj.tensorRightHom D s.η) := by
    rw [← tensorClassMap_left,s.fac,tensorClassMap_ofHom]
  have hs : ofHom (Obj.tensorRightHom D s.θ) ≫ tensorClassMap D (a ≫ b) =
      ofHom (Obj.tensorRightHom D s.η) ≫ tensorClassMap D b := by
    rw [← tensorClassMap_left,← Category.assoc,s.fac,tensorClassMap_left]
  calc
    _ = (tensorClassMap D s.inv ≫ ofHom (Obj.tensorRightHom D s.θ)) ≫ tensorClassMap D (a ≫ b) := by rw [hr,Category.id_comp]
    _ = tensorClassMap D s.inv ≫ (ofHom (Obj.tensorRightHom D s.η) ≫ tensorClassMap D b) := by rw [Category.assoc,hs]
    _ = tensorClassMap D a ≫ tensorClassMap D b := by rw [← hl,← Category.assoc,← Category.assoc,hr,Category.id_comp]


end Bost.KK
