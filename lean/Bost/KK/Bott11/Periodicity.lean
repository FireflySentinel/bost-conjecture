module

public import Bost.KK.Bott11.Rotation
public import Bost.KK.Bott11.BottNatural
public import Bost.KK.Bott11.BottDirac
public import Bost.KK.RealTensor.StableFinal
public import Bost.Criterion.ComplexificationPlane
public import Bost.KK.SuspensionIteration

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence ScalarIndex MeyerNest RealTensor Criterion

universe u v

set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]

theorem object_hom_ext {D : Obj.{u} ℝ PUnit.{1}} {A Z : Obj.{u} ℝ G}
    {f g : EquivHom (object D A) Z} (h : ∀ d a, f.toHom (tmul d a) = g.toHom (tmul d a)) :
    f = g := by
  have hc (φ : (object D A).alg.carrier →⋆ₙₐ[ℝ] Z.alg.carrier) : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun x => by
      rw [one_mul]
      exact RealCStar.norm_map_le (𝕜 := ℝ) Z.admissible.2.1 φ x
  exact EquivHom.ext fun x => DFunLike.congr_fun
    (hom_ext (D := D.alg.carrier) (A := A.alg.carrier) (f := f.toHom) (g := g.toHom) (hc _) (hc _) h)
    x

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem exists_tensorExtension (A : Obj.{u} ℝ G) :
    Nonempty (MeyerExtension (RealTensor.functor A)) := by
  have hH := functor_homotopyInvariant A
  have hM := functor_moritaStable A
  have hE := functor_splitExact A
  refine ⟨MeyerExtension.ofHomNaturality (RealTensor.functor A)
    (fun {X Y} x => Universal.classValue hH hM hE x) ?_ ?_ ?_⟩
  · intro X Y f
    exact Universal.classValue_ofHom hH hM hE f
  · intro X Y Z f x
    exact Universal.classValue_left hH hM hE f x
  · intro X Y Z x f
    exact Universal.classValue_right hH hM hE x f

def tensorExtension (A : Obj.{u} ℝ G) : MeyerExtension (RealTensor.functor A) :=
  Classical.choice (exists_tensorExtension A)

section TensorLeft

variable (A : Obj.{u} ℝ G)

def tensorMap {D D' : Obj.{u} ℝ PUnit.{1}} (x : D ⟶ D') : object D A ⟶ object D' A :=
  (tensorExtension A).map (X := D) (Y := D') x

theorem tensorMap_comp {D D' D'' : Obj.{u} ℝ PUnit.{1}} (x : D ⟶ D') (y : D' ⟶ D'') :
    tensorMap A (x ≫ y) = tensorMap A x ≫ tensorMap A y :=
  (tensorExtension A).map_comp (X := D) (Y := D') (Z := D'') x y

theorem tensorMap_id (D : Obj.{u} ℝ PUnit.{1}) : tensorMap A (𝟙 D) = 𝟙 (object D A) :=
  (tensorExtension A).map_id D

theorem tensorMap_ofHom {D D' : Obj.{u} ℝ PUnit.{1}} (f : EquivHom D D') :
    tensorMap A (ofHom f) = ofHom (coefficientHom A f) :=
  (tensorExtension A).map_ofHom (X := D) (Y := D') f

def tensorLeft : Obj.{u} ℝ PUnit.{1} ⥤ Obj.{u} ℝ G where
  obj D := object D A
  map x := tensorMap A x
  map_id D := tensorMap_id A D
  map_comp x y := tensorMap_comp A x y

theorem tensorMap_rightHom {A' : Obj.{u} ℝ G} (h : EquivHom A A') {D D' : Obj.{u} ℝ PUnit.{1}}
    (x : D ⟶ D') :
    ofHom (rightHom D h) ≫ tensorMap A' x = tensorMap A x ≫ ofHom (rightHom D' h) := by
  let τ : RealTensor.functor A ⟶ RealTensor.functor A' :=
    { app := fun Z => ofHom (rightHom Z h)
      naturality := fun Z Z' f => by
        let Y : Obj.{u} ℝ PUnit.{1} := Z
        let Y' : Obj.{u} ℝ PUnit.{1} := Z'
        let f' : EquivHom Y Y' := f
        change ofHom (coefficientHom A f') ≫ ofHom (rightHom Y' h) =
          ofHom (rightHom Y h) ≫ ofHom (coefficientHom A' f')
        rw [← ofHom_comp, ← ofHom_comp]
        refine congrArg ofHom (object_hom_ext fun d a => ?_)
        change (rightHom Y' h).toHom ((coefficientHom A f').toHom (tmul d a)) =
          (coefficientHom A' f').toHom ((rightHom Y h).toHom (tmul d a))
        rw [coefficientHom_tmul, rightHom_tmul, rightHom_tmul, coefficientHom_tmul] }
  exact (tensorExtension A).naturality (tensorExtension A') τ (X := D) (Y := D') x

end TensorLeft

def commIso (D A : Obj.{u} ℝ PUnit.{1}) : object D A ≅ object A D where
  hom := ofHom (commEquivHom D A)
  inv := ofHom (commEquivHom A D)
  hom_inv_id := by
    rw [← ofHom_comp, ← ofHom_id]
    exact congrArg ofHom (EquivHom.ext fun x => commHom_commHom _ _ x)
  inv_hom_id := by
    rw [← ofHom_comp, ← ofHom_id]
    exact congrArg ofHom (EquivHom.ext fun x => commHom_commHom _ _ x)

def unitRight (D : Obj.{u} ℝ PUnit.{1}) : object D unitObj ≅ D :=
  commIso D unitObj ≪≫ lidIso D

def rightEquivHom (D : Obj.{u} ℝ PUnit.{1}) : EquivHom (object D unitObj) D :=
  (commEquivHom D unitObj).comp (lidEquivHom D)

theorem unitRight_hom (D : Obj.{u} ℝ PUnit.{1}) :
    (unitRight D).hom = ofHom (rightEquivHom D) := (ofHom_comp _ _).symm

theorem rightEquivHom_tmul (D : Obj.{u} ℝ PUnit.{1}) (d : D.alg.carrier)
    (r : (unitObj.{u}).alg.carrier) : (rightEquivHom D).toHom (tmul d r) = r.down • d := by
  change lidHom D (commHom D.alg.carrier (unitObj.{u}).alg.carrier (tmul d r)) = _
  rw [commHom_tmul, lidHom_tmul]

theorem commEquivHom_unit : commEquivHom unitObj.{u} unitObj = EquivHom.id _ := by
  refine object_hom_ext fun d e => ?_
  change commHom (unitObj.{u}).alg.carrier (unitObj.{u}).alg.carrier (tmul d e) = tmul d e
  rw [commHom_tmul]
  have h (x : (unitObj.{u}).alg.carrier) : x = x.down • oneElement :=
    ULift.down_injective (mul_one x.down).symm
  have hs (r : ℝ) (x y : (unitObj.{u}).alg.carrier) : tmul (r • x) y = tmul x (r • y) := by
    change tens _ _ ((r • x) ⊗ₜ y) = tens _ _ (x ⊗ₜ (r • y))
    rw [TensorProduct.smul_tmul]
  have hl (r : ℝ) (x y : (unitObj.{u}).alg.carrier) : tmul (r • x) y = r • tmul x y := by
    change tens _ _ ((r • x) ⊗ₜ y) = r • tens _ _ (x ⊗ₜ y)
    rw [← map_smul, TensorProduct.smul_tmul']
  have hr (r : ℝ) (x y : (unitObj.{u}).alg.carrier) : tmul x (r • y) = r • tmul x y :=
    (hs r x y).symm.trans (hl r x y)
  rw [h d, h e, hl, hl, hr, hr, smul_comm]

theorem unitRight_natural {D D' : Obj.{u} ℝ PUnit.{1}} (x : D ⟶ D') :
    tensorMap unitObj x ≫ (unitRight D').hom = (unitRight D).hom ≫ x := by
  refine KK_natural_ofHom (U := tensorLeft unitObj) (V := 𝟭 _) (fun Z => (unitRight Z).hom)
    (fun {Z Z'} f => ?_) x
  change tensorMap unitObj (ofHom f) ≫ (unitRight Z').hom = (unitRight Z).hom ≫ ofHom f
  rw [tensorMap_ofHom, unitRight_hom, unitRight_hom, ← ofHom_comp, ← ofHom_comp]
  refine congrArg ofHom (object_hom_ext fun d r => ?_)
  change (rightEquivHom Z').toHom ((coefficientHom unitObj f).toHom (tmul d r)) =
    f.toHom ((rightEquivHom Z).toHom (tmul d r))
  rw [coefficientHom_tmul, rightEquivHom_tmul, rightEquivHom_tmul, map_smul]

theorem commEquivHom_natural {D D' E : Obj.{u} ℝ PUnit.{1}} (f : EquivHom D D') :
    ofHom (coefficientHom E f) ≫ (commIso D' E).hom =
      (commIso D E).hom ≫ ofHom (rightHom E f) := by
  change ofHom (coefficientHom E f) ≫ ofHom (commEquivHom D' E) =
    ofHom (commEquivHom D E) ≫ ofHom (rightHom E f)
  rw [← ofHom_comp, ← ofHom_comp]
  refine congrArg ofHom (object_hom_ext fun d a => ?_)
  change commHom D'.alg.carrier E.alg.carrier ((coefficientHom E f).toHom (tmul d a)) =
    (rightHom E f).toHom (commHom D.alg.carrier E.alg.carrier (tmul d a))
  rw [coefficientHom_tmul, commHom_tmul, commHom_tmul, rightHom_tmul]

theorem commEquivHom_natural_right {E D D' : Obj.{u} ℝ PUnit.{1}} (f : EquivHom D D') :
    ofHom (rightHom E f) ≫ (commIso E D').hom =
      (commIso E D).hom ≫ ofHom (coefficientHom E f) := by
  change ofHom (rightHom E f) ≫ ofHom (commEquivHom E D') =
    ofHom (commEquivHom E D) ≫ ofHom (coefficientHom E f)
  rw [← ofHom_comp, ← ofHom_comp]
  refine congrArg ofHom (object_hom_ext fun d a => ?_)
  change commHom E.alg.carrier D'.alg.carrier ((rightHom E f).toHom (tmul d a)) =
    (coefficientHom E f).toHom (commHom E.alg.carrier D.alg.carrier (tmul d a))
  rw [rightHom_tmul, commHom_tmul, commHom_tmul, coefficientHom_tmul]

def negationIso : object unitObj.{u} unitPlane.{u} ≅ object unitObj unitPlane where
  hom := ofHom (rightHom unitObj negation)
  inv := ofHom (rightHom unitObj negation)
  hom_inv_id := by
    rw [← ofHom_comp, ← ofHom_id]
    refine congrArg ofHom (object_hom_ext fun d a => ?_)
    change (rightHom unitObj negation).toHom ((rightHom unitObj negation).toHom (tmul d a)) =
      tmul d a
    rw [rightHom_tmul, rightHom_tmul]
    exact congrArg (tmul d)
      (congrArg (fun φ : EquivHom unitPlane.{u} unitPlane => φ.toHom a) negation_negation)
  inv_hom_id := by
    rw [← ofHom_comp, ← ofHom_id]
    refine congrArg ofHom (object_hom_ext fun d a => ?_)
    change (rightHom unitObj negation).toHom ((rightHom unitObj negation).toHom (tmul d a)) =
      tmul d a
    rw [rightHom_tmul, rightHom_tmul]
    exact congrArg (tmul d)
      (congrArg (fun φ : EquivHom unitPlane.{u} unitPlane => φ.toHom a) negation_negation)

theorem diracClass_bottClass_unit :
    diracClass unitObj.{u} ≫ bottClass unitObj = 𝟙 unitPlane := by
  set α : unitPlane.{u} ⟶ unitObj := diracClass unitObj with hα
  set β : unitObj.{u} ⟶ unitPlane := bottClass unitObj with hβ
  have h : β ≫ α = 𝟙 unitObj := bottClass_diracClass unitObj
  let w (D : Obj.{u} ℝ PUnit.{1}) : object D unitObj ⟶ object D unitPlane :=
    (commIso D unitObj).hom ≫ tensorMap D β ≫ (commIso unitPlane D).hom
  have hw : tensorMap unitObj α ≫ w unitObj = w unitPlane ≫ tensorMap unitPlane α := by
    refine KK_natural_ofHom (U := tensorLeft unitObj) (V := tensorLeft unitPlane) w
      (fun {D D'} f => ?_) α
    change tensorMap unitObj (ofHom f) ≫ (commIso D' unitObj).hom ≫
        tensorMap D' β ≫ (commIso unitPlane D').hom =
      ((commIso D unitObj).hom ≫ tensorMap D β ≫ (commIso unitPlane D).hom) ≫
        tensorMap unitPlane (ofHom f)
    rw [tensorMap_ofHom, tensorMap_ofHom,
      reassoc_of% commEquivHom_natural (E := unitObj) f,
      reassoc_of% tensorMap_rightHom D f β,
      commEquivHom_natural_right (E := unitPlane) f, Category.assoc, Category.assoc]
  have h₀ : (commIso unitObj.{u} unitObj).hom = 𝟙 _ := by
    change ofHom (commEquivHom unitObj unitObj) = _
    rw [commEquivHom_unit, ofHom_id]
  have hl : tensorMap unitObj α ≫ w unitObj =
      tensorMap unitObj (α ≫ β) ≫ (commIso unitPlane unitObj).hom := by
    change tensorMap unitObj α ≫ (commIso unitObj unitObj).hom ≫
      tensorMap unitObj β ≫ (commIso unitPlane unitObj).hom = _
    rw [h₀, Category.id_comp, tensorMap_comp, Category.assoc]
  have hr : w unitPlane ≫ tensorMap unitPlane α =
      (commIso unitPlane unitObj).hom ≫ (negationIso.{u}).hom := by
    have hν : (commIso unitPlane.{u} unitPlane).hom = ofHom (rightHom unitPlane negation) :=
      ofHom_commEquivHom
    change ((commIso unitPlane unitObj).hom ≫ tensorMap unitPlane β ≫
      (commIso unitPlane unitPlane).hom) ≫ tensorMap unitPlane α =
        (commIso unitPlane unitObj).hom ≫ ofHom (rightHom unitObj negation)
    rw [hν, ← tensorMap_rightHom unitPlane negation β, Category.assoc,
      Category.assoc, ← tensorMap_comp, h, tensorMap_id, Category.comp_id]
  have hi : tensorMap unitObj (α ≫ β) =
      (commIso unitPlane unitObj).hom ≫ (negationIso.{u}).hom ≫
        (commIso unitPlane unitObj).inv := by
    rw [← Category.assoc, ← hr, ← hw, hl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hn : tensorMap unitObj (α ≫ β) ≫ (unitRight unitPlane).hom =
      (unitRight unitPlane).hom ≫ (α ≫ β) := unitRight_natural (α ≫ β)
  have : IsIso (α ≫ β) := by
    have he : α ≫ β = (unitRight unitPlane).inv ≫ ((commIso unitPlane unitObj) ≪≫
        negationIso.{u} ≪≫ (commIso unitPlane unitObj).symm ≪≫ unitRight unitPlane).hom := by
      rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
        ← Category.assoc negationIso.hom, ← Category.assoc (commIso unitPlane unitObj).hom, ← hi,
        hn, Iso.inv_hom_id_assoc]
    rw [he]
    infer_instance
  refine (cancel_epi (α ≫ β)).1 ?_
  rw [Category.assoc, ← Category.assoc β α β, h, Category.id_comp, Category.comp_id]

def tensorEquiv (A : Obj.{u} ℝ G) {D D' : Obj.{u} ℝ PUnit.{1}} (e : D ≅ D') :
    object D A ≅ object D' A :=
  (tensorLeft A).mapIso e

def planeUnitIso (A : Obj.{u} ℝ G) : planeObj A ≅ A :=
  (planeTensorIso A).symm ≪≫
    tensorEquiv A ⟨diracClass unitObj, bottClass unitObj, diracClass_bottClass_unit,
      bottClass_diracClass unitObj⟩ ≪≫ lidIso A

theorem planeUnitIso_natural {A A' : Obj.{u} ℝ G} (f : EquivHom A A') :
    ofHom (planeHom f) ≫ (planeUnitIso A').hom = (planeUnitIso A).hom ≫ ofHom f := by
  have h₁ : (planeTensorIso A).hom ≫ ofHom (planeHom f) =
      ofHom (rightHom unitPlane f) ≫ (planeTensorIso A').hom := by
    change ofHom (planeTensorHom A) ≫ ofHom (planeHom f) =
      ofHom (rightHom unitPlane f) ≫ ofHom (planeTensorHom A')
    rw [← ofHom_comp, ← ofHom_comp]
    refine congrArg ofHom (object_hom_ext fun d a => ?_)
    change (planeHom f).toHom (planeCLM A (tmul d a)) =
      planeCLM A' ((rightHom unitPlane f).toHom (tmul d a))
    rw [rightHom_tmul, planeCLM_tmul, planeCLM_tmul, planeHom_planeTmul]
  have h₂ : ofHom (rightHom unitObj f) ≫ (lidIso A').hom = (lidIso A).hom ≫ ofHom f := by
    change ofHom (rightHom unitObj f) ≫ ofHom (lidEquivHom A') =
      ofHom (lidEquivHom A) ≫ ofHom f
    rw [← ofHom_comp, ← ofHom_comp]
    refine congrArg ofHom (object_hom_ext fun d a => ?_)
    change lidHom A' ((rightHom unitObj f).toHom (tmul d a)) = f.toHom (lidHom A (tmul d a))
    rw [rightHom_tmul, lidHom_tmul, lidHom_tmul]
    exact (f.toHom.toDistribMulActionHom.map_smul d.down a).symm
  have h₃ : ofHom (planeHom f) ≫ (planeTensorIso A').inv =
      (planeTensorIso A).inv ≫ ofHom (rightHom unitPlane f) := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h₁, Iso.inv_hom_id_assoc]
  change ofHom (planeHom f) ≫ (planeTensorIso A').inv ≫ tensorMap A' (diracClass unitObj) ≫
      (lidIso A').hom =
    ((planeTensorIso A).inv ≫ tensorMap A (diracClass unitObj) ≫ (lidIso A).hom) ≫ ofHom f
  rw [reassoc_of% h₃, reassoc_of% tensorMap_rightHom A f (diracClass unitObj), h₂, Category.assoc,
    Category.assoc]

theorem diracClass_bottClass (X : Obj.{u} ℝ G) :
    diracClass X ≫ bottClass X = 𝟙 (planeObj X) := by
  let θ (A : Obj.{u} ℝ G) : A ⟶ A := bottClass A ≫ (planeUnitIso A).hom
  have hθ {A A' : Obj.{u} ℝ G} (x : A ⟶ A') : x ≫ θ A' = θ A ≫ x := by
    refine KK_natural_ofHom (U := 𝟭 _) (V := 𝟭 _) θ (fun {A A'} f => ?_) x
    change ofHom f ≫ bottClass A' ≫ (planeUnitIso A').hom =
      (bottClass A ≫ (planeUnitIso A).hom) ≫ ofHom f
    rw [reassoc_of% bottClass_natural f, Category.assoc]
    exact congrArg (bottClass A ≫ ·) (planeUnitIso_natural f)
  have h₁ : ((planeUnitIso X).inv ≫ diracClass X) ≫ θ X = 𝟙 X := by
    rw [hθ]
    change (bottClass X ≫ (planeUnitIso X).hom) ≫ (planeUnitIso X).inv ≫ diracClass X = 𝟙 X
    rw [Category.assoc, Iso.hom_inv_id_assoc, bottClass_diracClass]
  change ((planeUnitIso X).inv ≫ diracClass X) ≫ bottClass X ≫ (planeUnitIso X).hom = 𝟙 X at h₁
  have h₂ := congrArg (fun y => (planeUnitIso X).hom ≫ y ≫ (planeUnitIso X).inv) h₁
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
    Category.id_comp] using h₂

def bottIso (X : Obj.{u} ℝ G) : X ≅ planeObj X :=
  ⟨bottClass X, diracClass X, bottClass_diracClass X, diracClass_bottClass X⟩

def coneSuspensionIso (X : Obj.{u} ℝ G) :
    X ≅ (KKCone.obj (Criterion.complexificationHom X)).susp :=
  bottIso X ≪≫ Criterion.planeConeIso X

def coneShiftIso (X : Obj.{u} ℝ G) :
    MeyerNest.Stable.mk (KK.suspension : Obj.{u} ℝ G ⥤ Obj.{u} ℝ G)
        (KKCone.obj (Criterion.complexificationHom X)) 0 ≅
      (MeyerNest.Stable.mk (KK.suspension : Obj.{u} ℝ G ⥤ Obj.{u} ℝ G) X 0)⟦(1 : ℤ)⟧ :=
  MeyerNest.Stable.suspIso KK.suspension (KKCone.obj (Criterion.complexificationHom X)) 0 (-1)
      rfl ≪≫
    (MeyerNest.Stable.incl KK.suspension (-1)).mapIso (coneSuspensionIso X).symm

end Bost.KK.Bott11
