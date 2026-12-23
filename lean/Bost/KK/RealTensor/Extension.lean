module

public import Bost.KK.RealTensor.StableFinal
public import Bost.Criterion.Universal

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.KK.RealTensor

open Analytic Statement Criterion

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (A : Obj.{u} ℝ G)

def extension : MeyerExtension (functor A) :=
  MeyerExtension.ofHomNaturality (functor A)
    (fun x => Universal.classValue (functor_homotopyInvariant A) (functor_moritaStable A)
      (functor_splitExact A) x)
    (fun f => Universal.classValue_ofHom (functor_homotopyInvariant A) (functor_moritaStable A)
      (functor_splitExact A) f)
    (fun f x => Universal.classValue_left (functor_homotopyInvariant A) (functor_moritaStable A)
      (functor_splitExact A) f x)
    (fun x f => Universal.classValue_right (functor_homotopyInvariant A) (functor_moritaStable A)
      (functor_splitExact A) x f)

def tensorFunctor : Obj.{u} ℝ PUnit.{1} ⥤ Obj.{u} ℝ G where
  obj D := object D A
  map {D D'} x := (extension A).map (X := D) (Y := D') x
  map_id D := (extension A).map_id D
  map_comp {D D' D''} x y := (extension A).map_comp (X := D) (Y := D') (Z := D'') x y

theorem tensorFunctor_map_ofHom {D D' : Obj.{u} ℝ PUnit.{1}} (f : EquivHom D D') :
    (tensorFunctor A).map (ofHom f) = ofHom (coefficientHom A f) :=
  (extension A).map_ofHom (X := D) (Y := D') f

theorem tensorFunctor_map_zero (D D' : Obj.{u} ℝ PUnit.{1}) :
    (tensorFunctor A).map (0 : D ⟶ D') = 0 := by
  rw [← ofHom_zero, tensorFunctor_map_ofHom, ← ofHom_zero]
  refine congrArg ofHom (EquivHom.ext fun x => ?_)
  change (coefficientHom A (EquivHom.zero D D')).toHom x = 0
  have h : (coefficientHom A (EquivHom.zero D D')).toHom = 0 :=
    hom_ext (D := D.alg.carrier) (A := A.alg.carrier) (f := (coefficientHom A
      (EquivHom.zero D D')).toHom) (g := 0) (continuous_map _ _) continuous_const fun d a => by
        change (coefficientHom A (EquivHom.zero D D')).toHom (tmul d a) = 0
        rw [coefficientHom_tmul]
        change tens D'.alg.carrier A.alg.carrier (0 ⊗ₜ a) = 0
        rw [TensorProduct.zero_tmul, map_zero]
  exact DFunLike.congr_fun h x

end Bost.KK.RealTensor
