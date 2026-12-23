module

public import Bost.KK.RealTensor.ConeBase
public import Bost.KK.RealTensor.Flat
public import Bost.KK.RealTensor.ComplexIso
public import Bost.KK.Complexify.ClassMap
public import Bost.Criterion.ComplexificationTriangle

@[expose] public noncomputable section

open scoped TensorProduct unitInterval

namespace Bost.KK.RealTensor

open Analytic Statement Existence MeyerNest Criterion

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (A : Obj.{u} ℝ G)

abbrev complexLine : Obj.{u} ℂ PUnit.{1} := Complexify.obj realUnit.{u}

abbrev unitComplexification : EquivHom realUnit.{u} (Realify.obj complexLine.{u}) :=
  complexificationHom realUnit.{u}

abbrev coefficientComplexification : EquivHom A (Realify.obj (Complexify.obj A)) :=
  complexificationHom A

abbrev unitCone : Obj.{u} ℝ PUnit.{1} := KKCone.obj unitComplexification.{u}

abbrev coefficientCone : Obj.{u} ℝ G := KKCone.obj (coefficientComplexification A)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem realify_smul_apply (r : ℝ) (w : (Realify.obj (Complexify.obj A)).alg.carrier) :
    (show (Complexify.obj A).alg.carrier from r • w) =
      (r : ℂ) • (show (Complexify.obj A).alg.carrier from w) := by
  let := (Complexify.obj A).alg.realSpace
  have := (Complexify.obj A).alg.realTower
  exact (algebraMap_smul ℂ r (show (Complexify.obj A).alg.carrier from w)).symm

def complexPart : (Realify.obj (Complexify.obj A)).alg.carrier →⋆ₙₐ[ℝ]
    Product (Realify.obj complexLine.{u}) A :=
  let κ := imaginaryPart A (Y₁ := complexLine.{u}) (Y₂ := Complexify.obj A)
    (Complexify.form realUnit.{u}) (Complexify.form A)
  { toFun := fun w => κ (show (Complexify.obj A).alg.carrier from w)
    map_smul' := fun r w => by
      have e : r • (show (Complexify.obj A).alg.carrier from w) =
          (r : ℂ) • (show (Complexify.obj A).alg.carrier from w) :=
        (algebraMap_smul ℂ r (show (Complexify.obj A).alg.carrier from w)).symm
      exact (congrArg κ ((realify_smul_apply A r w).trans e.symm)).trans (map_smul κ r _)
    map_zero' := map_zero κ
    map_add' := fun a b => map_add κ _ _
    map_mul' := fun a b => map_mul κ _ _
    map_star' := fun a => map_star κ _ }

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem complexPart_bijective : Function.Bijective (complexPart A) :=
  imaginaryPart_bijective A (Complexify.form realUnit.{u}) (Complexify.form A)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem complexPart_apply (w : (Realify.obj (Complexify.obj A)).alg.carrier) :
    complexPart A w =
      tmul (unitElement (Complexify.form realUnit.{u}))
          ((Complexify.form A).re (show (Complexify.obj A).alg.carrier from w)) +
        tmul (imaginaryElement (Complexify.form realUnit.{u}))
          ((Complexify.form A).im (show (Complexify.obj A).alg.carrier from w)) := rfl

def complexSplit : Product (Realify.obj complexLine.{u}) A →⋆ₙₐ[ℝ]
    (Realify.obj (Complexify.obj A)).alg.carrier :=
  (NonUnitalStarAlgHom.ofClass
    (StarAlgEquiv.ofBijective (complexPart A) (complexPart_bijective A)).symm)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem complexPart_split (z : Product (Realify.obj complexLine.{u}) A) :
    complexPart A (complexSplit A z) = z :=
  (StarAlgEquiv.ofBijective (complexPart A) (complexPart_bijective A)).apply_symm_apply z

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem complexSplit_part (w : (Realify.obj (Complexify.obj A)).alg.carrier) :
    complexSplit A (complexPart A w) = w :=
  (StarAlgEquiv.ofBijective (complexPart A) (complexPart_bijective A)).symm_apply_apply w

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem complexSplit_norm (z : Product (Realify.obj complexLine.{u}) A) :
    ‖complexSplit A z‖ = ‖z‖ := by
  have h (w : (Realify.obj (Complexify.obj A)).alg.carrier) : ‖complexPart A w‖ = ‖w‖ :=
    imaginaryPart_norm A (Complexify.form realUnit.{u}) (Complexify.form A) w
  exact (h _).symm.trans (congrArg norm (complexPart_split A z))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem continuous_complexSplit : Continuous (complexSplit A) :=
  (AddMonoidHomClass.isometry_of_norm (complexSplit A) (complexSplit_norm A)).continuous

def scalarSplit : Product (realUnit.{u}) A →⋆ₙₐ[ℝ] A.alg.carrier :=
  (NonUnitalStarAlgHom.ofClass
    (StarAlgEquiv.ofBijective (unitInclusion A) (unitInclusion_bijective A)).symm)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem scalarSplit_tmul (r : (realUnit.{u}).alg.carrier) (a : A.alg.carrier) :
    scalarSplit A (tmul r a) = (show ℝ from ULift.down r) • a := by
  have h : tmul r a = unitInclusion A ((show ℝ from ULift.down r) • a) := by
    change tens _ _ (r ⊗ₜ a) = tens _ _ (realOne ⊗ₜ ((show ℝ from ULift.down r) • a))
    conv_lhs => rw [realOne_smul r]
    rw [TensorProduct.smul_tmul]
  rw [h]
  exact (StarAlgEquiv.ofBijective (unitInclusion A) (unitInclusion_bijective A)).symm_apply_apply _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem unitInclusion_split (z : Product (realUnit.{u}) A) :
    unitInclusion A (scalarSplit A z) = z :=
  (StarAlgEquiv.ofBijective (unitInclusion A) (unitInclusion_bijective A)).apply_symm_apply z

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem continuous_scalarSplit : Continuous (scalarSplit A) := by
  have h (z : Product (realUnit.{u}) A) : ‖scalarSplit A z‖ = ‖z‖ :=
    (norm_tmul_one A _).symm.trans (congrArg norm (unitInclusion_split A z))
  exact (AddMonoidHomClass.isometry_of_norm (scalarSplit A) h).continuous

def conePoint : (unitCone.{u}).alg.carrier →⋆ₙₐ[ℝ] (realUnit.{u}).alg.carrier :=
  (KKCone.proj unitComplexification.{u}).toHom

def conePath (t : I) : (unitCone.{u}).alg.carrier →⋆ₙₐ[ℝ]
    (Realify.obj complexLine.{u}).alg.carrier where
  toFun q := (show MeyerNest.Cone.sub (KKCone.hom unitComplexification.{u}) from q).1.2 t
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem continuous_conePath (q : (unitCone.{u}).alg.carrier) :
    Continuous fun t => conePath.{u} t q :=
  (show MeyerNest.Cone.sub (KKCone.hom unitComplexification.{u}) from q).1.2.continuous

theorem conePath_zero (q : (unitCone.{u}).alg.carrier) : conePath.{u} 0 q = 0 :=
  (show MeyerNest.Cone.sub (KKCone.hom unitComplexification.{u}) from q).2.1

theorem conePath_one (q : (unitCone.{u}).alg.carrier) :
    conePath.{u} 1 q = (unitComplexification.{u}).toHom (conePoint.{u} q) :=
  (show MeyerNest.Cone.sub (KKCone.hom unitComplexification.{u}) from q).2.2

def pointComponent : Product (unitCone.{u}) A →⋆ₙₐ[ℝ] A.alg.carrier :=
  (scalarSplit A).comp (map conePoint.{u} (NonUnitalStarAlgHom.id ℝ A.alg.carrier))

def pathValue (t : I) : Product (unitCone.{u}) A →⋆ₙₐ[ℝ]
    (Realify.obj (Complexify.obj A)).alg.carrier :=
  (complexSplit A).comp (map (conePath.{u} t) (NonUnitalStarAlgHom.id ℝ A.alg.carrier))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem continuous_pathValue (z : Product (unitCone.{u}) A) :
    Continuous fun t => pathValue A t z :=
  (continuous_complexSplit A).comp
    (continuous_map_family (T := I) (fun t => conePath.{u} t) continuous_conePath z)

def pathComponent (z : Product (unitCone.{u}) A) :
    C(I, (Realify.obj (Complexify.obj A)).alg.carrier) :=
  ⟨fun t => pathValue A t z, continuous_pathValue A z⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem pathComponent_zero (z : Product (unitCone.{u}) A) : pathValue A 0 z = 0 := by
  have h : map (conePath.{u} 0) (NonUnitalStarAlgHom.id ℝ A.alg.carrier) z = 0 :=
    DFunLike.congr_fun (hom_ext (D := (unitCone.{u}).alg.carrier) (A := A.alg.carrier)
      (f := map (conePath.{u} 0) (NonUnitalStarAlgHom.id ℝ A.alg.carrier)) (g := 0)
      (continuous_map _ _) continuous_const fun q a => by
        rw [map_tmul, conePath_zero]
        change tens _ _ (0 ⊗ₜ a) = 0
        rw [TensorProduct.zero_tmul, map_zero]) z
  change complexSplit A (map (conePath.{u} 0) (NonUnitalStarAlgHom.id ℝ A.alg.carrier) z) = 0
  rw [h, map_zero]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem complexPart_complexification (x : A.alg.carrier) :
    complexPart A ((coefficientComplexification A).toHom x) =
      tmul (unitElement (Complexify.form realUnit.{u})) x := by
  rw [complexPart_apply]
  change tmul _ ((Complexify.form A).re ((Complexify.form A).ι x)) +
    tmul _ ((Complexify.form A).im ((Complexify.form A).ι x)) = _
  rw [(Complexify.form A).re_ι, (Complexify.form A).im_ι]
  have h : tmul (imaginaryElement (Complexify.form realUnit.{u})) (0 : A.alg.carrier) = 0 := by
    change tens _ _ (_ ⊗ₜ (0 : A.alg.carrier)) = 0
    rw [TensorProduct.tmul_zero, map_zero]
  rw [h, add_zero]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem pathComponent_one (z : Product (unitCone.{u}) A) :
    pathValue A 1 z = (coefficientComplexification A).toHom (pointComponent A z) := by
  let F : Product (unitCone.{u}) A →⋆ₙₐ[ℝ] Product (Realify.obj complexLine.{u}) A :=
    map (conePath.{u} 1) (NonUnitalStarAlgHom.id ℝ A.alg.carrier)
  let H : Product (unitCone.{u}) A →⋆ₙₐ[ℝ] Product (Realify.obj complexLine.{u}) A :=
    (complexPart A).comp ((coefficientComplexification A).toHom.comp (pointComponent A))
  have hF : Continuous F := continuous_map _ _
  have hH : Continuous H := by
    have h₁ : Continuous (complexPart A) :=
      (AddMonoidHomClass.isometry_of_norm (complexPart A) fun w =>
        imaginaryPart_norm A (Complexify.form realUnit.{u}) (Complexify.form A) w).continuous
    have h₂ : Continuous (coefficientComplexification A).toHom :=
      (AddMonoidHomClass.isometry_of_norm (coefficientComplexification A).toHom fun x =>
        (Complexify.form A).norm_ι x).continuous
    exact h₁.comp (h₂.comp ((continuous_scalarSplit A).comp (continuous_map _ _)))
  have h : F = H := by
    refine hom_ext (D := (unitCone.{u}).alg.carrier) (A := A.alg.carrier) hF hH fun q a => ?_
    have h₁ : F (tmul q a) = tmul (conePath.{u} 1 q) a := map_tmul _ _ q a
    have h₂ : pointComponent A (tmul q a) =
        (show ℝ from ULift.down (conePoint.{u} q)) • a := by
      change scalarSplit A (map conePoint.{u} _ (tmul q a)) = _
      rw [map_tmul, scalarSplit_tmul]
      rfl
    change F (tmul q a) = complexPart A ((coefficientComplexification A).toHom
      (pointComponent A (tmul q a)))
    rw [h₁, h₂, complexPart_complexification, conePath_one]
    have h₃ : (unitComplexification.{u}).toHom (conePoint.{u} q) =
        (show ℝ from ULift.down (conePoint.{u} q)) •
          unitElement (Complexify.form realUnit.{u}) := by
      conv_lhs => rw [realOne_smul (conePoint.{u} q)]
      exact map_smul (unitComplexification.{u}).toHom _ _
    rw [h₃]
    change tens _ _ (_ ⊗ₜ a) = tens _ _ (_ ⊗ₜ (_ • a))
    rw [TensorProduct.smul_tmul]
  change complexSplit A (F z) = _
  rw [h]
  exact complexSplit_part A _

end Bost.KK.RealTensor
