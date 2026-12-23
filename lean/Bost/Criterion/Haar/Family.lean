module

public import Bost.Criterion.Haar.Top

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {A B C : Obj.{u} 𝕜 G}

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X]
  {Y W : CocompactSubspace G X}


namespace Top

attribute [local instance] group

structure Family (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X]
    (F : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{max u v}) where
  point : ∀ Y : CocompactSubspace G X, F.obj (spaceObj 𝕜 Y)
  compat : ∀ {Y W} (h : Y ≤ W), F.map (ofHom (restrict h)) (point W) = point Y

namespace Family

variable {F R : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{max u v}} (e : Family X F)

def transform (i : F ⟶ R) : Family X R where
  point Y := i.app _ (e.point Y)
  compat {Y W} h := by
    have hh := CategoryTheory.NatTrans.naturality i (ofHom (restrict h))
    exact (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hh.symm) (e.point W)).trans
      (congrArg (i.app (spaceObj 𝕜 Y)) (e.compat h))

variable [F.Additive] [R.Additive]

def stageMap (A : Obj.{u} 𝕜 G) (Y : CocompactSubspace G X) :
    (spaceObj 𝕜 Y ⟶ A) →+ F.obj A :=
  AddMonoidHom.mk' (fun x => F.map x (e.point Y)) fun x y => by
    rw [F.map_add]
    rfl

def assemble (A : Obj.{u} 𝕜 G) : space X A →+ F.obj A :=
  fromStages (e.stageMap A) (by
    intro Y W h x
    change F.map (ofHom (restrict h) ≫ x) (e.point W) = F.map x (e.point Y)
    rw [F.map_comp]
    exact congrArg (F.map x) (e.compat h))

theorem assemble_stage (x : spaceObj 𝕜 Y ⟶ A) :
    e.assemble A (stage Y A x) = F.map x (e.point Y) := rfl

theorem naturality (y : A ⟶ B) (a : space X A) :
    e.assemble B (map X y a) = F.map y (e.assemble A a) := by
  refine Top.induction (P := fun z => e.assemble B (map X y z) = F.map y (e.assemble A z)) ?_ a
  intro Y x
  rw [map_stage,assemble_stage,assemble_stage,F.map_comp]
  rfl

theorem factor_apply (i : F ⟶ R) (a : space X A) :
    i.app A (e.assemble A a) = (e.transform i).assemble A a := by
  refine Top.induction (P := fun z => i.app A (e.assemble A z) = (e.transform i).assemble A z) ?_ a
  intro Y x
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (i.naturality x)) (e.point Y)

def assembly : functor X ⟶ F ⋙ AddCommGrpCat.uliftFunctor.{u+1} where
  app A := AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp (e.assemble A))
  naturality A B y := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    exact congrArg ULift.up (e.naturality y a)

theorem factor (i : F ⟶ R) :
    e.assembly ≫ Functor.whiskerRight i AddCommGrpCat.uliftFunctor.{u+1} =
      (e.transform i).assembly := by
  ext A a
  exact congrArg ULift.up (e.factor_apply i (A := A) a)

end Family
end Top
end Bost.Criterion.Haar
