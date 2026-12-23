module

public import Bost.Criterion.Gamma.Element
public import Bost.Criterion.Naturality
public import Bost.Criterion.Haar.ReducedCoproduct
public import Bost.Criterion.Haar.Assembly
public import Bost.Criterion.Haar.ReducedLift
public import Mathlib.Algebra.Category.Grp.Ulift

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Gamma

open Analytic LocallyCompact Statement KK KK.Orbit Haar

universe u v w

def isColimitOfRetract {J C E : Type*} [Category J] [Category C] [Category E] (F H : C ⥤ E)
    (i : H ⟶ F) (r : F ⟶ H) (hir : ∀ X, i.app X ≫ r.app X = 𝟙 _) (K : J ⥤ C) (c : Cocone K)
    (hc : IsColimit (F.mapCocone c)) : IsColimit (H.mapCocone c) := by
  let t (s : Cocone (K ⋙ H)) : Cocone (K ⋙ F) :=
    { pt := s.pt
      ι := { app := fun j => r.app (K.obj j) ≫ s.ι.app j
             naturality := fun j k f =>
               (Category.assoc _ _ _).symm.trans
                 ((congrArg (· ≫ s.ι.app k) (r.naturality (K.map f))).trans
                   ((Category.assoc _ _ _).trans
                     ((congrArg (r.app (K.obj j) ≫ ·) (s.ι.naturality f)).trans
                       (Category.assoc _ _ _).symm))) } }
  refine
    { desc := fun s => i.app c.pt ≫ hc.desc (t s)
      fac := fun s j => ?_
      uniq := fun s m hm => ?_ }
  · have h : F.map (c.ι.app j) ≫ hc.desc (t s) = r.app (K.obj j) ≫ s.ι.app j := hc.fac (t s) j
    have hn : H.map (c.ι.app j) ≫ i.app c.pt = i.app (K.obj j) ≫ F.map (c.ι.app j) :=
      i.naturality (c.ι.app j)
    change H.map (c.ι.app j) ≫ i.app c.pt ≫ hc.desc (t s) = s.ι.app j
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hc.desc (t s)) hn).trans
      ((Category.assoc _ _ _).trans ((congrArg (i.app (K.obj j) ≫ ·) h).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.ι.app j) (hir _)).trans
          (Category.id_comp _))))))
  · have h : r.app c.pt ≫ m = hc.desc (t s) := by
      refine hc.uniq (t s) _ fun j => ?_
      have hr : F.map (c.ι.app j) ≫ r.app c.pt = r.app (K.obj j) ≫ H.map (c.ι.app j) :=
        r.naturality (c.ι.app j)
      change F.map (c.ι.app j) ≫ r.app c.pt ≫ m = r.app (K.obj j) ≫ s.ι.app j
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m) hr).trans
        ((Category.assoc _ _ _).trans (congrArg (r.app (K.obj j) ≫ ·) (hm j))))
    change m = i.app c.pt ≫ hc.desc (t s)
    exact (Category.id_comp m).symm.trans ((congrArg (· ≫ m) (hir c.pt).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (i.app c.pt ≫ ·) h)))

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  (S : Type (max u v)) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {A B : Obj.{max u v} ℂ G} (η : Obj.unit ⟶ A) (D : A ⟶ Obj.unit)

attribute [local instance] Top.group
attribute [local irreducible] HomotopyGroup.commGroup

def reducedFamily : Top.Family S (reducedLift.{max u v,v} μ 0) :=
  (family μ S).transform (reducedComparisonNat μ 0)

local notation "e" => reducedFamily μ S

attribute [local irreducible] reducedLift reducedFamily

omit [MeasurableSpace G] [BorelSpace G] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  [ProperSMul G S] in
theorem top_map_map {X Y Z : Obj.{max u v} ℂ G} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Top.space S X) :
    Top.map S g (Top.map S f a) = Top.map S (f ≫ g) a :=
  (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom ((Top.functor S).map_comp f g)) a).symm

theorem reducedLift_map_map {X Y Z : Obj.{max u v} ℂ G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : (reducedLift.{max u v,v} μ 0).obj X) :
    (reducedLift.{max u v,v} μ 0).map g ((reducedLift.{max u v,v} μ 0).map f z) = (reducedLift.{max u v,v} μ 0).map (f ≫ g) z :=
  (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom ((reducedLift.{max u v,v} μ 0).map_comp f g)) z).symm

section

variable (hγ : ∀ Y : CocompactSubspace G S,
  gammaClass η D (spaceObj ℂ Y) = 𝟙 (spaceObj ℂ Y))

include hγ

omit [MeasurableSpace G] [BorelSpace G] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  [ProperSMul G S] in
theorem top_map_gamma (B : Obj.{max u v} ℂ G) (a : Top.space S B) :
    Top.map S (gammaClass η D B) a = a := by
  refine Top.induction (P := fun z => Top.map S (gammaClass η D B) z = z) ?_ a
  intro Y x
  rw [Top.map_stage, gammaClass_naturality, hγ, Category.id_comp]

theorem map_gamma_assemble (B : Obj.{max u v} ℂ G) (a : Top.space S B) :
    (reducedLift.{max u v,v} μ 0).map (gammaClass η D B) ((e).assemble B a) = (e).assemble B a := by
  rw [← (e).naturality, top_map_gamma S η D hγ]

end

structure ProperDescent where
  map : ∀ B : Obj.{max u v} ℂ G, (reducedLift.{max u v,v} μ 0).obj (B.tensor A) →+ Top.space S (B.tensor A)
  naturality_hom : ∀ {B C : Obj.{max u v} ℂ G} (f : EquivHom B C) (z : (reducedLift.{max u v,v} μ 0).obj (B.tensor A)),
    map C ((reducedLift.{max u v,v} μ 0).map ((tensorRight A).map (ofHom f)) z) =
      Top.map S ((tensorRight A).map (ofHom f)) (map B z)
  assemble_map : ∀ (B : Obj.{max u v} ℂ G) (z : (reducedLift.{max u v,v} μ 0).obj (B.tensor A)),
    (e).assemble (B.tensor A) (map B z) = z
  map_assemble_dualDirac : ∀ Y : CocompactSubspace G S,
    map (spaceObj ℂ Y) ((e).assemble ((spaceObj ℂ Y).tensor A)
        (Top.stage Y ((spaceObj ℂ Y).tensor A) (dualDirac η (spaceObj ℂ Y)))) =
      Top.stage Y ((spaceObj ℂ Y).tensor A) (dualDirac η (spaceObj ℂ Y))

namespace ProperDescent

variable {μ S η} (α : ProperDescent μ S η)
  (hγ : ∀ Y : CocompactSubspace G S,
    gammaClass η D (spaceObj ℂ Y) = 𝟙 (spaceObj ℂ Y))

include α

theorem naturality {B C : Obj.{max u v} ℂ G} (f : B ⟶ C) (z : (reducedLift.{max u v,v} μ 0).obj (B.tensor A)) :
    α.map C ((reducedLift.{max u v,v} μ 0).map ((tensorRight A).map f) z) =
      Top.map S ((tensorRight A).map f) (α.map B z) := by
  let t (X : Obj.{max u v} ℂ G) :
      (tensorRight A ⋙ reducedLift.{max u v,v} μ 0 ⋙ AddCommGrpCat.uliftFunctor.{max u v+1}).obj X ⟶
        (tensorRight A ⋙ Top.functor S).obj X :=
    AddCommGrpCat.ofHom ((α.map X).comp AddEquiv.ulift.toAddMonoidHom)
  have h := Criterion.naturality t (fun {X Y} g => by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro w
    exact α.naturality_hom g w.down) f
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) ⟨z⟩

theorem map_assemble_top_dualDirac (B : Obj.{max u v} ℂ G) (a : Top.space S B) :
    α.map B ((e).assemble (B.tensor A) (Top.map S (dualDirac η B) a)) =
      Top.map S (dualDirac η B) a := by
  refine Top.induction (P := fun z => α.map B ((e).assemble (B.tensor A)
    (Top.map S (dualDirac η B) z)) = Top.map S (dualDirac η B) z) ?_ a
  intro Y x
  have h : Top.map S (dualDirac η B) (Top.stage Y B x) =
      Top.map S ((tensorRight A).map x) (Top.stage Y ((spaceObj ℂ Y).tensor A)
        (dualDirac η (spaceObj ℂ Y))) :=
    (Top.map_stage S (dualDirac η B) x).trans
      ((congrArg (Top.stage Y (B.tensor A)) (dualDirac_naturality η x)).trans
        (Top.map_stage S ((tensorRight A).map x) (dualDirac η (spaceObj ℂ Y))).symm)
  exact (congrArg (fun z => α.map B ((e).assemble (B.tensor A) z)) h).trans
    (((congrArg (α.map B) ((e).naturality ((tensorRight A).map x)
        (Top.stage Y ((spaceObj ℂ Y).tensor A) (dualDirac η (spaceObj ℂ Y))))).trans
      ((α.naturality x _).trans (congrArg (Top.map S ((tensorRight A).map x))
        (α.map_assemble_dualDirac Y)))).trans h.symm)

def retraction (B : Obj.{max u v} ℂ G) : (reducedLift.{max u v,v} μ 0).obj B →+ Top.space S B :=
  (Top.map S (tensorDirac D B)).comp ((α.map B).comp ((reducedLift.{max u v,v} μ 0).map (dualDirac η B)).hom)

theorem retraction_naturality {B C : Obj.{max u v} ℂ G} (f : B ⟶ C) (z : (reducedLift.{max u v,v} μ 0).obj B) :
    α.retraction D C ((reducedLift.{max u v,v} μ 0).map f z) = Top.map S f (α.retraction D B z) := by
  have h : (reducedLift.{max u v,v} μ 0).map (dualDirac η C) ((reducedLift.{max u v,v} μ 0).map f z) =
      (reducedLift.{max u v,v} μ 0).map ((tensorRight A).map f) ((reducedLift.{max u v,v} μ 0).map (dualDirac η B) z) :=
    (reducedLift_map_map μ f (dualDirac η C) z).trans
      ((congrArg (fun m => (reducedLift.{max u v,v} μ 0).map m z) (dualDirac_naturality η f)).trans
        (reducedLift_map_map μ (dualDirac η B) ((tensorRight A).map f) z).symm)
  exact (congrArg (fun w => Top.map S (tensorDirac D C) (α.map C w)) h).trans
    ((congrArg (Top.map S (tensorDirac D C))
        (α.naturality f ((reducedLift.{max u v,v} μ 0).map (dualDirac η B) z))).trans
      ((top_map_map S ((tensorRight A).map f) (tensorDirac D C)
          (α.map B ((reducedLift.{max u v,v} μ 0).map (dualDirac η B) z))).trans
        ((congrArg (fun m => Top.map S m (α.map B ((reducedLift.{max u v,v} μ 0).map (dualDirac η B) z)))
            (tensorDirac_naturality D f)).trans
          (top_map_map S (tensorDirac D B) f
            (α.map B ((reducedLift.{max u v,v} μ 0).map (dualDirac η B) z))).symm)))

include hγ

theorem retraction_assemble (B : Obj.{max u v} ℂ G) (a : Top.space S B) :
    α.retraction D B ((e).assemble B a) = a :=
  (congrArg (fun w => Top.map S (tensorDirac D B) (α.map B w))
      ((e).naturality (dualDirac η B) a).symm).trans
    ((congrArg (Top.map S (tensorDirac D B)) (α.map_assemble_top_dualDirac B a)).trans
      ((top_map_map S (dualDirac η B) (tensorDirac D B) a).trans
        ((congrArg (fun m => Top.map S m a) (dualDirac_dirac η D B)).trans
          (top_map_gamma S η D hγ B a))))

omit hγ in
theorem assemble_retraction (B : Obj.{max u v} ℂ G) (z : (reducedLift.{max u v,v} μ 0).obj B) :
    (e).assemble B (α.retraction D B z) = (reducedLift.{max u v,v} μ 0).map (gammaClass η D B) z :=
  ((e).naturality (tensorDirac D B) (α.map B ((reducedLift.{max u v,v} μ 0).map (dualDirac η B) z))).trans
    ((congrArg ((reducedLift.{max u v,v} μ 0).map (tensorDirac D B))
        (α.assemble_map B ((reducedLift.{max u v,v} μ 0).map (dualDirac η B) z))).trans
      ((reducedLift_map_map μ (dualDirac η B) (tensorDirac D B) z).trans
        (congrArg (fun m => (reducedLift.{max u v,v} μ 0).map m z) (dualDirac_dirac η D B))))

theorem assemble_injective (B : Obj.{max u v} ℂ G) : Function.Injective ((e).assemble B) :=
  Function.LeftInverse.injective (α.retraction_assemble D hγ B)

theorem range_assemble (B : Obj.{max u v} ℂ G) :
    Set.range ((e).assemble B) = Set.range ((reducedLift.{max u v,v} μ 0).map (gammaClass η D B)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a,rfl⟩
    exact ⟨_, map_gamma_assemble μ S η D hγ B a⟩
  · rintro _ ⟨z,rfl⟩
    exact ⟨_, α.assemble_retraction D B z⟩

theorem assemble_bijective_of_gamma (B : Obj.{max u v} ℂ G)
    (h : Function.Surjective ((reducedLift.{max u v,v} μ 0).map (gammaClass η D B))) :
    Function.Bijective ((e).assemble B) := by
  refine ⟨α.assemble_injective D hγ B, fun z => ?_⟩
  have hz : z ∈ Set.range ((reducedLift.{max u v,v} μ 0).map (gammaClass η D B)) := h z
  rwa [← α.range_assemble D hγ] at hz

def retractionNat :
    reducedLift.{max u v,v} μ 0 ⋙ AddCommGrpCat.uliftFunctor.{max u v+1} ⟶ Top.functor S where
  app B := AddCommGrpCat.ofHom ((α.retraction D B).comp AddEquiv.ulift.toAddMonoidHom)
  naturality B C f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    exact α.retraction_naturality D f z.down

include hγ in
theorem assembly_retractionNat (B : Obj.{max u v} ℂ G) :
    (e).assembly.app B ≫ (α.retractionNat D).app B = 𝟙 _ :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => α.retraction_assemble D hγ B a)

def topIsColimit {J : Type w} [Category J] (K : J ⥤ Obj.{max u v} ℂ G) (c : Cocone K)
    (hc : IsColimit ((reducedLift.{max u v,v} μ 0 ⋙ AddCommGrpCat.uliftFunctor.{max u v+1}).mapCocone c)) :
    IsColimit ((Top.functor S).mapCocone c) :=
  isColimitOfRetract (reducedLift.{max u v,v} μ 0 ⋙ AddCommGrpCat.uliftFunctor.{max u v+1})
    (Top.functor S) (e).assembly (α.retractionNat D) (α.assembly_retractionNat D hγ) K c hc

theorem top_preserves_of_reducedLift {J : Type w} [Category J] (K : J ⥤ Obj.{max u v} ℂ G)
    [PreservesColimit K (reducedLift.{max u v,v} μ 0 ⋙ AddCommGrpCat.uliftFunctor.{max u v+1})] :
    PreservesColimit K (Top.functor S) :=
  ⟨fun {c} hc => ⟨α.topIsColimit D hγ K c
    (isColimitOfPreserves (reducedLift.{max u v,v} μ 0 ⋙ AddCommGrpCat.uliftFunctor.{max u v+1}) hc)⟩⟩

theorem top_preserves_coproduct (I : Type) [Countable I] (X : I → Obj.{max u v} ℂ G) :
    PreservesColimit (Discrete.functor X) (Top.functor S) := by
  have : PreservesColimit (Discrete.functor X) (reducedLift.{max u v,v} μ 0) := reducedLift_preserves μ 0 X
  exact α.top_preserves_of_reducedLift D hγ (Discrete.functor X)

end ProperDescent

end Bost.Criterion.Gamma
