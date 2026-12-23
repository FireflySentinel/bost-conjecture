module

public import Bost.KK.Descent.Factorization
public import Bost.Criterion.Diagonal
public import Bost.Criterion.Universal.Properties
public import Bost.Criterion.Universal.MeyerMoritaFunctor
public import Bost.Criterion.Universal.MeyerClassRight
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace

namespace Bost.Criterion

open KK Statement

universe u v w w'

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

variable {D : Type w'} [Category.{w} D]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

structure MeyerExtension (F : StarObj.{u} 𝕜 G ⥤ D) where
  map : ∀ {X Y : StarObj.{u} 𝕜 G}, (toKK.obj X ⟶ toKK.obj Y) → (F.obj X ⟶ F.obj Y)
  map_id : ∀ X : StarObj.{u} 𝕜 G, map (𝟙 (toKK.obj X)) = 𝟙 (F.obj X)
  map_comp : ∀ {X Y Z : StarObj.{u} 𝕜 G} (x : toKK.obj X ⟶ toKK.obj Y)
    (y : toKK.obj Y ⟶ toKK.obj Z), map (x ≫ y) = map x ≫ map y
  map_ofHom : ∀ {X Y : StarObj.{u} 𝕜 G} (f : X ⟶ Y), map (toKK.map f) = F.map f

def MeyerExtension.ofHomNaturality (F : StarObj.{u} 𝕜 G ⥤ D)
    (map : ∀ {X Y : StarObj.{u} 𝕜 G}, (toKK.obj X ⟶ toKK.obj Y) → (F.obj X ⟶ F.obj Y))
    (hom : ∀ {X Y : StarObj.{u} 𝕜 G} (f : X ⟶ Y), map (toKK.map f) = F.map f)
    (left : ∀ {X Y Z : StarObj.{u} 𝕜 G} (f : X ⟶ Y) (x : toKK.obj Y ⟶ toKK.obj Z),
      map (toKK.map f ≫ x) = F.map f ≫ map x)
    (right : ∀ {X Y Z : StarObj.{u} 𝕜 G} (x : toKK.obj X ⟶ toKK.obj Y) (f : Y ⟶ Z),
      map (x ≫ toKK.map f) = map x ≫ F.map f) : MeyerExtension F where
  map := map
  map_id X := by
    rw [← toKK.map_id,hom,F.map_id]
  map_ofHom := hom
  map_comp {X Y Z} x y := by
    obtain ⟨s⟩ := nonempty_skandalisFactorization x
    let W : StarObj.{u} 𝕜 G := s.src
    let θ : W ⟶ X := s.θ
    let η : W ⟶ Y := s.η
    have hinv : map (𝟙 (toKK.obj X)) = 𝟙 (F.obj X) := by
      rw [← toKK.map_id,hom,F.map_id]
    have hcancel : map (X:=X) (Y:=W) s.inv ≫ F.map θ=𝟙 (F.obj X) := by
      rw [← right s.inv θ]
      exact (congrArg (fun t : toKK.obj X ⟶ toKK.obj X => map t) s.inv_hom).trans hinv
    have h : F.map θ≫map (x≫y)=F.map θ≫map x≫map y := by
      have h₁ : F.map θ≫map x=F.map η := by rw [← left,show toKK.map θ≫x=toKK.map η from s.fac,hom]
      rw [← left,← Category.assoc,show toKK.map θ≫x=toKK.map η from s.fac,left,
        ← Category.assoc (F.map θ),h₁]
    calc
      map (x≫y) = (map s.inv≫F.map θ)≫map (x≫y) := by rw [hcancel,Category.id_comp]
      _ = map x≫map y := by rw [Category.assoc,h,← Category.assoc,hcancel,Category.id_comp]

theorem exists_meyerExtension [Preadditive D] (F : StarObj.{u} 𝕜 G ⥤ D) (hH : HomotopyInvariant F)
    (hS : Stable F) (hE : SplitExact F) : Nonempty (MeyerExtension F) := by
  have hM := Universal.stable_moritaStable hH hS
  refine ⟨MeyerExtension.ofHomNaturality F (fun {X Y} x => Universal.classValue hH hM hE x) ?_ ?_ ?_⟩
  · intro X Y f
    exact Universal.classValue_ofHom hH hM hE f
  · intro X Y Z f x
    exact Universal.classValue_left hH hM hE f x
  · intro X Y Z x f
    exact Universal.classValue_right hH hM hE x f

theorem MeyerExtension.naturality {F F' : StarObj.{u} 𝕜 G ⥤ D}
    (e : MeyerExtension F) (e' : MeyerExtension F') (τ : F ⟶ F')
    {X Y : StarObj.{u} 𝕜 G} (x : toKK.obj X ⟶ toKK.obj Y) :
    τ.app X ≫ e'.map x = e.map x ≫ τ.app Y := by
  obtain ⟨s⟩ := nonempty_skandalisFactorization x
  let Z : StarObj.{u} 𝕜 G := s.src
  let f : Z ⟶ X := s.θ
  let g : Z ⟶ Y := s.η
  have hf : toKK.map f ≫ x = toKK.map g := s.fac
  have hi : e.map (X := X) (Y := Z) s.inv ≫ F.map f = 𝟙 (F.obj X) := by
    rw [← e.map_ofHom f, ← e.map_comp (X := X) (Y := Z) (Z := X) s.inv (toKK.map f)]
    exact (congrArg (fun a : toKK.obj X ⟶ toKK.obj X => e.map a) s.inv_hom).trans (e.map_id X)
  have hn : F.map f ≫ τ.app X ≫ e'.map x = F.map f ≫ e.map x ≫ τ.app Y := by
    rw [← Category.assoc, τ.naturality, Category.assoc, ← e'.map_ofHom f, ← e'.map_comp, hf,
      e'.map_ofHom, ← Category.assoc (F.map f), ← e.map_ofHom f, ← e.map_comp, hf, e.map_ofHom,
      τ.naturality]
  calc
    _ = (e.map (X := X) (Y := Z) s.inv ≫ F.map f) ≫ τ.app X ≫ e'.map x := by
      rw [hi, Category.id_comp]
    _ = _ := by rw [Category.assoc, hn, ← Category.assoc, hi, Category.id_comp]

theorem MeyerExtension.map_eq {F : StarObj.{u} 𝕜 G ⥤ D} (e₁ e₂ : MeyerExtension F)
    {X Y : StarObj.{u} 𝕜 G} (x : toKK.obj X ⟶ toKK.obj Y) : e₁.map x = e₂.map x := by
  simpa only [NatTrans.id_app, Category.id_comp, Category.comp_id] using
    e₂.naturality e₁ (𝟙 F) x

def meyerExtension [Preadditive D] (F : StarObj.{u} 𝕜 G ⥤ D) (hH : HomotopyInvariant F)
    (hS : Stable F) (hE : SplitExact F) : MeyerExtension F :=
  Classical.choice (exists_meyerExtension F hH hS hE)

def meyerLift [Preadditive D] (F : StarObj.{u} 𝕜 G ⥤ D) (hH : HomotopyInvariant F) (hS : Stable F)
    (hE : SplitExact F) : Obj.{u} 𝕜 G ⥤ D where
  obj X := F.obj X
  map {X Y} x := (meyerExtension F hH hS hE).map (X := X) (Y := Y) x
  map_id X := (meyerExtension F hH hS hE).map_id X
  map_comp {X Y Z} x y := (meyerExtension F hH hS hE).map_comp (X := X) (Y := Y) (Z := Z) x y

section Lift

variable [Preadditive D] (F : StarObj.{u} 𝕜 G ⥤ D) (hH : HomotopyInvariant F) (hS : Stable F)
  (hE : SplitExact F)

theorem meyerLift_obj (X : StarObj.{u} 𝕜 G) : (meyerLift F hH hS hE).obj (toKK.obj X) = F.obj X :=
  rfl

theorem meyerLift_map {X Y : StarObj.{u} 𝕜 G} (x : toKK.obj X ⟶ toKK.obj Y) :
    (meyerLift F hH hS hE).map x = (meyerExtension F hH hS hE).map x := rfl

theorem meyerLift_map_ofHom {X Y : StarObj.{u} 𝕜 G} (f : X ⟶ Y) :
    (meyerLift F hH hS hE).map (toKK.map f) = F.map f :=
  (meyerExtension F hH hS hE).map_ofHom f

namespace Diagonal

open Preadditive CategoryTheory.Limits

include hE in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem diagonal_eq (X : StarObj.{u} 𝕜 G) :
    F.map (diag X) = F.map (left X) + F.map (right X) := by
  obtain ⟨r, h₁, h₂, h₃, h₄⟩ := hE (left X) (snd X) (right X)
    (fun _ _ h => congrArg Prod.fst h)
    (fun x => ⟨fun h => ⟨x.1, Prod.ext rfl h.symm⟩, by rintro ⟨x, rfl⟩; rfl⟩)
    (fun _ => rfl)
  obtain ⟨_, _, _, h₅, _⟩ := hE (right X) (fst X) (left X)
    (fun _ _ h => congrArg Prod.snd h)
    (fun x => ⟨fun h => ⟨x.2, Prod.ext h.symm rfl⟩, by rintro ⟨x, rfl⟩; rfl⟩)
    (fun _ => rfl)
  have hl : left X ≫ fst X = 𝟙 X := EquivHom.ext fun _ => rfl
  have hd₁ : diag X ≫ fst X = 𝟙 X := EquivHom.ext fun _ => rfl
  have hd₂ : diag X ≫ snd X = 𝟙 X := EquivHom.ext fun _ => rfl
  have hr : F.map (fst X) = r := by
    calc
      _ = (r ≫ F.map (left X) + F.map (snd X) ≫ F.map (right X)) ≫ F.map (fst X) := by
        rw [h₄, Category.id_comp]
      _ = _ := by rw [add_comp, Category.assoc, Category.assoc, h₅, comp_zero, add_zero,
        ← F.map_comp, hl, F.map_id, Category.comp_id]
  rw [← hr] at h₄
  calc
    _ = F.map (diag X) ≫ (F.map (fst X) ≫ F.map (left X) + F.map (snd X) ≫ F.map (right X)) := by
      rw [h₄, Category.comp_id]
    _ = _ := by rw [comp_add, ← Category.assoc, ← Category.assoc, ← F.map_comp (diag X) (fst X), ← F.map_comp (diag X) (snd X),
      hd₁, hd₂, F.map_id, Category.id_comp, Category.id_comp]

theorem map_add (X Y : StarObj.{u} 𝕜 G) (x y : toKK.obj X ⟶ toKK.obj Y) :
    (meyerLift F hH hS hE).map (x + y) =
      (meyerLift F hH hS hE).map x + (meyerLift F hH hS hE).map y := by
  let w := toKK.map (fst X) ≫ x + toKK.map (snd X) ≫ y
  have ll : left X ≫ fst X = 𝟙 X := EquivHom.ext fun _ => rfl
  have rr : right X ≫ snd X = 𝟙 X := EquivHom.ext fun _ => rfl
  have lr : toKK.map (left X ≫ snd X) = 0 := ofHom_zero _ _
  have rl : toKK.map (right X ≫ fst X) = 0 := ofHom_zero _ _
  have hd₁ : diag X ≫ fst X = 𝟙 X := EquivHom.ext fun _ => rfl
  have hd₂ : diag X ≫ snd X = 𝟙 X := EquivHom.ext fun _ => rfl
  have hw : toKK.map (diag X) ≫ w = x + y := by
    unfold w
    rw [comp_add, ← Category.assoc, ← Category.assoc, ← toKK.map_comp, ← toKK.map_comp,
      hd₁, hd₂, toKK.map_id, Category.id_comp, Category.id_comp]
  have hx : toKK.map (left X) ≫ w = x := by
    unfold w
    rw [comp_add, ← Category.assoc, ← Category.assoc, ← toKK.map_comp, ← toKK.map_comp,
      ll, lr, toKK.map_id, Category.id_comp, zero_comp, add_zero]
  have hy : toKK.map (right X) ≫ w = y := by
    unfold w
    rw [comp_add, ← Category.assoc, ← Category.assoc, ← toKK.map_comp, ← toKK.map_comp,
      rr, rl, toKK.map_id, Category.id_comp, zero_comp, zero_add]
  rw [← hw, ← hx, ← hy, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    meyerLift_map_ofHom, meyerLift_map_ofHom, meyerLift_map_ofHom, diagonal_eq F hE]
  exact Preadditive.add_comp _ _ _ _ _ _

end Diagonal

theorem meyerLift_additive : (meyerLift F hH hS hE).Additive where
  map_add {X Y x y} := Diagonal.map_add F hH hS hE X Y x y

def MeyerExtension.ofIso (L : Obj.{u} 𝕜 G ⥤ D) (e : ∀ X : StarObj.{u} 𝕜 G, L.obj (toKK.obj X) ≅ F.obj X)
    (he : ∀ {X Y : StarObj.{u} 𝕜 G} (f : X ⟶ Y), L.map (toKK.map f) ≫ (e Y).hom = (e X).hom ≫ F.map f) :
    MeyerExtension F where
  map {X Y} x := (e X).inv ≫ L.map x ≫ (e Y).hom
  map_id X := by
    change (e X).inv ≫ L.map (𝟙 (toKK.obj X)) ≫ (e X).hom = 𝟙 _
    rw [L.map_id (toKK.obj X), Category.id_comp, Iso.inv_hom_id]
  map_comp {X Y Z} x y := by
    change (e X).inv ≫ L.map (x ≫ y) ≫ (e Z).hom =
      ((e X).inv ≫ L.map x ≫ (e Y).hom) ≫ ((e Y).inv ≫ L.map y ≫ (e Z).hom)
    rw [L.map_comp x y]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  map_ofHom f := by rw [he f, Iso.inv_hom_id_assoc]

theorem meyerLift_unique (L : Obj.{u} 𝕜 G ⥤ D)
    (e : ∀ X : StarObj.{u} 𝕜 G, L.obj (toKK.obj X) ≅ F.obj X)
    (he : ∀ {X Y : StarObj.{u} 𝕜 G} (f : X ⟶ Y), L.map (toKK.map f) ≫ (e Y).hom = (e X).hom ≫ F.map f)
    {X Y : StarObj.{u} 𝕜 G} (x : toKK.obj X ⟶ toKK.obj Y) :
    L.map x = (e X).hom ≫ (meyerExtension F hH hS hE).map x ≫ (e Y).inv := by
  rw [← MeyerExtension.map_eq (MeyerExtension.ofIso F L e he) (meyerExtension F hH hS hE) x]
  change L.map x = (e X).hom ≫ ((e X).inv ≫ L.map x ≫ (e Y).hom) ≫ (e Y).inv
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

end Lift

theorem meyerLift_naturality [Preadditive D] {F F' : StarObj.{u} 𝕜 G ⥤ D}
    (hH : HomotopyInvariant F) (hS : Stable F) (hE : SplitExact F)
    (hH' : HomotopyInvariant F') (hS' : Stable F') (hE' : SplitExact F') (τ : F ⟶ F')
    {X Y : StarObj.{u} 𝕜 G} (x : toKK.obj X ⟶ toKK.obj Y) :
    τ.app X ≫ (meyerExtension F' hH' hS' hE').map x = (meyerExtension F hH hS hE).map x ≫ τ.app Y :=
  (meyerExtension F hH hS hE).naturality (meyerExtension F' hH' hS' hE') τ x

end Bost.Criterion
