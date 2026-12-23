module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace Bost.Analytic

section Cutoff

variable {C : Type*} [Category C] [Preadditive C]
    {I : Type*} [Preorder I] [DecidableEq I] (Y : I → C)
    (restrict : ∀ {i k : I}, i ≤ k → (Y k ⟶ Y i))

def sourceTransition (A : C) (i k : I) (h : i ≤ k) :
    (Y i ⟶ A) →+ (Y k ⟶ A) :=
  Preadditive.leftComp A (restrict h)

abbrev AssemblySource (A : C) :=
  AddCommGroup.DirectLimit (fun i => Y i ⟶ A) (sourceTransition Y restrict A)

def sourceMap {A B : C} (x : A ⟶ B) : AssemblySource Y restrict A →+
    AssemblySource Y restrict B :=
  AddCommGroup.DirectLimit.map (fun _ => Preadditive.rightComp _ x) (by
    intro i k h
    apply AddMonoidHom.ext
    intro f
    exact Category.assoc (restrict h) f x)

variable (F : C ⥤ AddCommGrpCat) [F.Additive]
    (e : ∀ i, F.obj (Y i))
    (he : ∀ i k (h : i ≤ k), F.map (restrict h) (e k) = e i)

def cutoffEvaluation (A : C) (i : I) : (Y i ⟶ A) →+ F.obj A where
  toFun f := F.map f (e i)
  map_zero' := by simp
  map_add' f g := by simp

def assemblyOfCutoff (A : C) : AssemblySource Y restrict A →+ F.obj A :=
  AddCommGroup.DirectLimit.lift _ _ _ (cutoffEvaluation Y F e A) (by
    intro i k h f
    change F.map (restrict h ≫ f) (e k) = F.map f (e i)
    rw [F.map_comp]
    change F.map f (F.map (restrict h) (e k)) = F.map f (e i)
    rw [he i k h])

@[simp] theorem assemblyOfCutoff_of {A : C} (i : I) (x : Y i ⟶ A) :
    assemblyOfCutoff Y restrict F e he A (AddCommGroup.DirectLimit.of _ _ i x) =
      F.map x (e i) := by
  rw [assemblyOfCutoff, AddCommGroup.DirectLimit.lift_of]
  rfl

@[simp] theorem sourceMap_of {A B : C} (x : A ⟶ B) (i : I) (f : Y i ⟶ A) :
    sourceMap Y restrict x (AddCommGroup.DirectLimit.of _ _ i f) =
      AddCommGroup.DirectLimit.of (fun k => Y k ⟶ B) (sourceTransition Y restrict B) i (f ≫ x) := by
  rw [sourceMap, AddCommGroup.DirectLimit.map_apply_of]
  rfl

variable [Nonempty I] [IsDirectedOrder I]

def assemblySourceFunctor : C ⥤ AddCommGrpCat where
  obj A := AddCommGrpCat.of (AssemblySource Y restrict A)
  map x := AddCommGrpCat.ofHom (sourceMap Y restrict x)
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro a
    induction a using AddCommGroup.DirectLimit.induction_on with
    | ih i f =>
      change sourceMap Y restrict (𝟙 A) (AddCommGroup.DirectLimit.of _ _ i f) =
        AddCommGroup.DirectLimit.of _ _ i f
      rw [sourceMap_of, Category.comp_id]
  map_comp {A B D} x y := by
    apply ConcreteCategory.hom_ext
    intro a
    induction a using AddCommGroup.DirectLimit.induction_on with
    | ih i f =>
      change sourceMap Y restrict (x ≫ y) (AddCommGroup.DirectLimit.of _ _ i f) =
        sourceMap Y restrict y (sourceMap Y restrict x (AddCommGroup.DirectLimit.of _ _ i f))
      rw [sourceMap_of, sourceMap_of, sourceMap_of, Category.assoc]

theorem assemblyOfCutoff_natural {A B : C} (x : A ⟶ B)
    (a : AssemblySource Y restrict A) :
    F.map x (assemblyOfCutoff Y restrict F e he A a) =
      assemblyOfCutoff Y restrict F e he B (sourceMap Y restrict x a) := by
  induction a using AddCommGroup.DirectLimit.induction_on with
  | ih i f =>
    rw [sourceMap, AddCommGroup.DirectLimit.map_apply_of, assemblyOfCutoff_of,
      assemblyOfCutoff_of]
    change F.map x (F.map f (e i)) = F.map (f ≫ x) (e i)
    rw [F.map_comp]
    rfl

def assemblyNat : assemblySourceFunctor Y restrict ⟶ F where
  app A := AddCommGrpCat.ofHom (assemblyOfCutoff Y restrict F e he A)
  naturality := by
    intro A B x
    apply ConcreteCategory.hom_ext
    intro a
    exact (assemblyOfCutoff_natural Y restrict F e he x a).symm

variable {F} {R : C ⥤ AddCommGrpCat} [R.Additive]

theorem assemblyOfCutoff_compare (q : F ⟶ R)
    (he' : ∀ i k (h : i ≤ k), R.map (restrict h) (q.app (Y k) (e k)) = q.app (Y i) (e i))
    (A : C) (a : AssemblySource Y restrict A) :
    q.app A (assemblyOfCutoff Y restrict F e he A a) =
      assemblyOfCutoff Y restrict R (fun i => q.app (Y i) (e i)) he' A a := by
  induction a using AddCommGroup.DirectLimit.induction_on with
  | ih i f =>
    rw [assemblyOfCutoff_of, assemblyOfCutoff_of]
    exact congrArg (fun m : F.obj (Y i) ⟶ R.obj A => m (e i)) (q.naturality f)

theorem assemblyNat_compare (q : F ⟶ R)
    (he' : ∀ i k (h : i ≤ k), R.map (restrict h) (q.app (Y k) (e k)) = q.app (Y i) (e i)) :
    assemblyNat Y restrict F e he ≫ q =
      assemblyNat Y restrict R (fun i => q.app (Y i) (e i)) he' := by
  apply NatTrans.ext
  funext A
  apply ConcreteCategory.hom_ext
  exact assemblyOfCutoff_compare Y restrict e he q he' A

end Cutoff

section Localization

variable {C A : Type*} [Category C] [Category A]
    [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Abelian A]
    (F : C ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ]

theorem isIso_shiftMap_of_vanishing (T : Triangle C) (hT : T ∈ distTriang C)
    (hN : ∀ n : ℤ, IsZero ((F.shift n).obj T.obj₃)) (n : ℤ) :
    IsIso ((F.shift n).map T.mor₁) := by
  have h₁ : Mono ((F.shift n).map T.mor₁) :=
    (F.homologySequence_mono_shift_map_mor₁_iff T hT (n - 1) n (by omega)).2
      ((hN (n - 1)).eq_of_src _ _)
  have h₂ : Epi ((F.shift n).map T.mor₁) :=
    (F.homologySequence_epi_shift_map_mor₁_iff T hT n).2 ((hN n).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end Localization

section Comparison

variable {C A : Type*} [Category C] [Category A]
    {T F R : C ⥤ A} (mu : T ⟶ F) (muReduced : T ⟶ R) (i : F ⟶ R)
    (compat : mu ≫ i = muReduced)
    {P B : C} (d : P ⟶ B)
    [IsIso (T.map d)] [IsIso (F.map d)] [IsIso (i.app P)] [IsIso (muReduced.app P)]

include compat in
omit [IsIso (F.map d)] [IsIso (muReduced.app P)] in
theorem assembly_transport :
    mu.app B = inv (T.map d) ≫ muReduced.app P ≫ inv (i.app P) ≫ F.map d := by
  have h : mu.app P ≫ i.app P = muReduced.app P :=
    congrArg (fun f : T ⟶ R => f.app P) compat
  have hP : mu.app P = muReduced.app P ≫ inv (i.app P) := by
    rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  calc
    mu.app B = inv (T.map d) ≫ (T.map d ≫ mu.app B) := by simp
    _ = inv (T.map d) ≫ (mu.app P ≫ F.map d) := by rw [mu.naturality]
    _ = _ := by rw [hP, Category.assoc]

include compat d in
theorem assembly_isIso : IsIso (mu.app B) := by
  rw [assembly_transport mu muReduced i compat d]
  infer_instance

end Comparison

end Bost.Analytic
