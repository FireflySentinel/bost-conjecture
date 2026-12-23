module

public import Bost.KK.Orbit.ProperSourceDirac
public import Bost.Criterion.Gamma.TensorMor

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory

namespace Bost.Criterion.Gamma

open KK KK.Orbit External

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {P Q A B C : Obj.{u} ℂ G}

theorem tensorDirac_unit (B : Obj.{u} ℂ G) : tensorDirac (𝟙 Obj.unit) B = (rightUnit B).hom := by
  unfold tensorDirac rightUnit
  rw [(tensorRight B).map_id]
  erw [Category.id_comp]
  rfl

theorem rightUnit_naturality (f : B ⟶ C) :
    (tensorRight Obj.unit).map f ≫ (rightUnit C).hom = (rightUnit B).hom ≫ f := by
  rw [← tensorDirac_unit, ← tensorDirac_unit]
  exact tensorDirac_naturality (𝟙 Obj.unit) f

theorem rightUnit_inv_naturality (f : B ⟶ C) :
    (rightUnit B).inv ≫ (tensorRight Obj.unit).map f = f ≫ (rightUnit C).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← rightUnit_naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

theorem tensorDirac_eq (d : P ⟶ Obj.unit) (B : Obj.{u} ℂ G) :
    tensorDirac d B = tensorMor d B ≫ (rightUnit B).hom := by
  unfold tensorDirac tensorMor rightUnit
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc (tensorFlipIso Obj.unit B).hom, tensorFlip_flip, Category.id_comp]

theorem tensorMor_naturality (d : P ⟶ Q) (f : B ⟶ C) :
    (tensorRight P).map f ≫ tensorMor d C = tensorMor d B ≫ (tensorRight Q).map f := by
  apply KK_natural_ofHom (U := tensorRight P) (V := tensorRight Q) (tensorMor d) _ f
  intro X Y g
  have hflip : ofHom (tensorLeftHom Q g) ≫ (tensorFlipIso Q Y).hom =
      (tensorFlipIso Q X).hom ≫ (tensorRight Q).map (ofHom g) := by
    have h : (tensorRight Q).map (ofHom g) ≫ (tensorFlipIso Y Q).hom =
        (tensorFlipIso X Q).hom ≫ ofHom (tensorLeftHom Q g) := by
      rw [tensorRight_map_hom]
      exact tensorFlipSquare Q g
    have h' := congrArg (fun t => (tensorFlipIso Q X).hom ≫ t ≫ (tensorFlipIso Q Y).hom) h
    simp only [Category.assoc] at h'
    rw [tensorFlip_flip] at h'
    erw [Category.comp_id] at h'
    rw [← Category.assoc, tensorFlip_flip] at h'
    erw [Category.id_comp] at h'
    exact h'.symm
  have hflip' : (tensorRight P).map (ofHom g) ≫ (tensorFlipIso Y P).hom =
      (tensorFlipIso X P).hom ≫ ofHom (tensorLeftHom P g) := by
    rw [tensorRight_map_hom]
    exact tensorFlipSquare P g
  unfold tensorMor
  rw [← Category.assoc, hflip', Category.assoc, ← Category.assoc (ofHom (tensorLeftHom P g)),
    ← tensorSquare g d, Category.assoc ((tensorRight X).map d), hflip]
  simp only [Category.assoc]

def dualDirac (η : Obj.unit ⟶ A) (B : Obj.{u} ℂ G) : B ⟶ B.tensor A :=
  (rightUnit B).inv ≫ tensorMor η B

def gammaClass (η : Obj.unit ⟶ A) (D : A ⟶ Obj.unit) (B : Obj.{u} ℂ G) : B ⟶ B :=
  (rightUnit B).inv ≫ tensorDirac (η ≫ D) B

theorem dualDirac_dirac (η : Obj.unit ⟶ A) (D : A ⟶ Obj.unit) (B : Obj.{u} ℂ G) :
    dualDirac η B ≫ tensorDirac D B = gammaClass η D B := by
  unfold dualDirac gammaClass
  rw [Category.assoc, tensorDirac_eq D, ← Category.assoc (tensorMor η B), tensorMor_comp,
    ← tensorDirac_eq]

theorem dualDirac_naturality (η : Obj.unit ⟶ A) (f : B ⟶ C) :
    f ≫ dualDirac η C = dualDirac η B ≫ (tensorRight A).map f := by
  unfold dualDirac
  rw [← Category.assoc, ← rightUnit_inv_naturality, Category.assoc, tensorMor_naturality,
    Category.assoc]

theorem gammaClass_naturality (η : Obj.unit ⟶ A) (D : A ⟶ Obj.unit) (f : B ⟶ C) :
    f ≫ gammaClass η D C = gammaClass η D B ≫ f := by
  unfold gammaClass
  rw [← Category.assoc, ← rightUnit_inv_naturality, Category.assoc, tensorDirac_naturality,
    Category.assoc]

end Bost.Criterion.Gamma
