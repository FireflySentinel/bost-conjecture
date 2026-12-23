module

public import Bost.Criterion.Gamma.CornerPointMaps

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace Bost.Criterion.Gamma

open Analytic Statement KK KK.ScalarIndex

universe u v

attribute [local irreducible] HomotopyGroup.commGroup

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.Analytic.nonUnitalKComparisonMap

theorem eqToHom_conj_of_heq {C : Type*} [Category C] {a b c d : C} (q : a = c) (r : b = d)
    (m : a ⟶ b) (n : c ⟶ d) (h : HEq m n) : eqToHom q.symm ≫ m ≫ eqToHom r = n := by
  subst q r
  cases h
  exact (Category.id_comp _).trans (Category.comp_id _)

variable [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

theorem pointNatSource_map {X X' : Obj.{u} ℂ singletonGroup} (f : EquivHom X X') :
    pointNatSourceMap.{u,v} (ofHom f) = AddCommGrpCat.ofHom
      ((AddEquiv.ulift.symm.toAddMonoidHom.comp
        (nonUnitalKComparisonMap.{u} f.toHom.toNonUnitalAlgHom (Criterion.Haar.continuous f) 0)).comp
          AddEquiv.ulift.toAddMonoidHom) := by
  have hm : (pointNatSource.{u,v}).map (ofHom f) = AddCommGrpCat.uliftFunctor.{v,u}.map
      (AddCommGrpCat.ofHom (nonUnitalKComparisonMap.{u} f.toHom.toNonUnitalAlgHom
        (Criterion.Haar.continuous f) 0)) :=
    congrArg AddCommGrpCat.uliftFunctor.{v,u}.map
      (congrArg AddCommGrpCat.ofHom (scalarKMap_ofHom f))
  exact eqToHom_conj_of_heq (pointNatSource_obj.{u,v} X) (pointNatSource_obj.{u,v} X') _ _
    (heq_of_eq hm)

end Bost.Criterion.Gamma
