module

public import Bost.KK.Suspension
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Whiskering
public import Bost.KTheory.SuspensionSectionsK
public import Bost.KK.Descent.Factorization
public import Bost.MeyerNest.KKCone.Basic

@[expose] public section

noncomputable section
open CategoryTheory

namespace Bost.KK

universe u v

section Iteration

variable {C : Type u} [Category.{v} C] (F : C ⥤ C)

def functorIterate : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => F ⋙ functorIterate n

def functorIterate_succ_right (n : ℕ) : functorIterate F (n+1) ≅ functorIterate F n ⋙ F := by
  induction n with
  | zero => exact F.rightUnitor ≪≫ F.leftUnitor.symm
  | succ n ih =>
    exact Functor.isoWhiskerLeft F ih ≪≫ (Functor.associator F (functorIterate F n) F).symm

instance functorIterate_faithful [F.Faithful] (n : ℕ) : (functorIterate F n).Faithful := by
  induction n with
  | zero => exact Functor.Faithful.id
  | succ n ih =>
    let _ := ih
    exact Functor.Faithful.comp F (functorIterate F n)

theorem faithful_of_iterate_iso_id (n : ℕ) (e : functorIterate F (n + 1) ≅ 𝟭 C) : F.Faithful :=
  Functor.Faithful.of_comp_iso (F := F) (G := functorIterate F n) e

theorem full_of_iterate_iso_id (n : ℕ) (e : functorIterate F (n + 1) ≅ 𝟭 C) : F.Full := by
  let _ : F.Faithful := faithful_of_iterate_iso_id F n e
  exact Functor.Full.of_comp_faithful_iso (F := F) (G := functorIterate F n) e

def iso_of_split_natural (β : 𝟭 C ⟶ F) (α : F ⟶ 𝟭 C)
    (h : ∀ X, β.app X ≫ α.app X = 𝟙 X)
    (hc : ∀ X, F.map (β.app X) = β.app (F.obj X)) : F ≅ 𝟭 C where
  hom := α
  inv := β
  hom_inv_id := by
    ext X
    have e := α.naturality (β.app X)
    change F.map (β.app X) ≫ α.app (F.obj X) = α.app X ≫ β.app X at e
    rw [hc,h] at e
    exact e.symm
  inv_hom_id := by
    ext X
    exact h X


def iso_of_natural_split (β : 𝟭 C ⟶ F) (α : ∀ X, F.obj X ⟶ X)
    (h : ∀ X, β.app X ≫ α X = 𝟙 X)
    (hc : ∀ X, F.map (β.app X) = β.app (F.obj X)) : 𝟭 C ≅ F := by
  have h' (X : C) : α X ≫ β.app X = 𝟙 (F.obj X) := by
    have hn := β.naturality (α X)
    change α X ≫ β.app X = β.app (F.obj X) ≫ F.map (α X) at hn
    rw [← hc,← F.map_comp,h] at hn
    exact hn.trans (F.map_id X)
  exact NatIso.ofComponents (fun X =>
    {hom := β.app X
     inv := α X
     hom_inv_id := h X
     inv_hom_id := h' X}) (fun f => β.naturality f)

end Iteration


open scoped ZeroAtInfty unitInterval
open Statement Analytic KTheory LocallyCompact.CellBoundary

section Cubes

variable {𝕜 : Type} [RCLike 𝕜] {A : Type u} [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

noncomputable def cubeCurry (n : ℕ) (f : Susp (n+1) A) : Susp 1 (Susp n A) :=
  Classical.choose (suspendOne_surjective (𝕜 := 𝕜) (A := Susp n A) (cubeCurrying (𝕜 := 𝕜) n f))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeCurry_spec (n : ℕ) (f : Susp (n+1) A) :
    suspendOne (𝕜 := 𝕜) (cubeCurry (𝕜 := 𝕜) n f) = cubeCurrying (𝕜 := 𝕜) n f :=
  Classical.choose_spec (suspendOne_surjective (𝕜 := 𝕜) (A := Susp n A) (cubeCurrying (𝕜 := 𝕜) n f))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeCurry_apply (n : ℕ) (f : Susp (n+1) A) (t : openCube 1) (s : openCube n) :
    cubeCurry (𝕜 := 𝕜) n f t s =
      f ⟨Fin.cons (α := fun _ => I) (t.val 0) s.val,
        (finCons_mem_openCube n (t.val 0) s.val).mpr
          ⟨⟨fun h => t.property ⟨0,Or.inl h⟩, fun h => t.property ⟨0,Or.inr h⟩⟩,s.property⟩⟩ := by
  have hT : (fun _ : Fin 1 => t.val 0) = t.val := by funext i; fin_cases i; rfl
  have ht := congrArg (fun z => z.val (t.val 0)) (cubeCurry_spec (𝕜 := 𝕜) n f)
  have ht := (suspendOne_evaluate (𝕜 := 𝕜) (cubeCurry (𝕜 := 𝕜) n f) (t.val 0)).symm.trans ht
  rw [hT] at ht
  change extendZeroC0 (isOpen_openCube 1) (cubeCurry (𝕜 := 𝕜) n f) t.val = _ at ht
  rw [extendZeroC0_apply_of_mem _ _ _ t.property] at ht
  let q := Fin.cons (α := fun _ => I) (t.val 0) s.val
  have hq : q ∈ openCube (n+1) :=
    (finCons_mem_openCube n (t.val 0) s.val).mpr
      ⟨⟨fun h => t.property ⟨0,Or.inl h⟩,fun h => t.property ⟨0,Or.inr h⟩⟩,s.property⟩
  have hs := cubeCurrying_evaluate (𝕜 := 𝕜) n f (t.val 0) s.val
  rw [← ht] at hs
  change extendZeroC0 (isOpen_openCube n) (cubeCurry (𝕜 := 𝕜) n f t) s.val =
    extendZeroC0 (isOpen_openCube (n+1)) f q at hs
  rw [extendZeroC0_apply_of_mem _ _ _ s.property, extendZeroC0_apply_of_mem _ _ _ hq] at hs
  exact hs

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeCurry_bijective (n : ℕ) : Function.Bijective (cubeCurry (𝕜 := 𝕜) (A := A) n) := by
  constructor
  · intro f g h
    apply (cubeCurryingHom_isometry (𝕜 := 𝕜) (A := A) n).injective
    change cubeCurrying (𝕜 := 𝕜) n f = cubeCurrying (𝕜 := 𝕜) n g
    rw [← cubeCurry_spec (𝕜 := 𝕜) n f, ← cubeCurry_spec (𝕜 := 𝕜) n g, h]
  · intro f
    obtain ⟨g,hg⟩ := cubeCurryingHom_surjective (𝕜 := 𝕜) (A := A) n (suspendOne (𝕜 := 𝕜) f)
    refine ⟨g, (suspendOne_isometry (𝕜 := 𝕜) (A := Susp n A)).injective ?_⟩
    exact (cubeCurry_spec (𝕜 := 𝕜) n g).trans hg

variable [StarRing A] [NormedStarGroup A]

def cubeCurryStarHom (n : ℕ) : Susp (n+1) A →⋆ₙₐ[𝕜] Susp 1 (Susp n A) where
  toFun := cubeCurry (𝕜 := 𝕜) n
  map_zero' := by ext t s; rw [cubeCurry_apply]; rfl
  map_add' f g := by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    apply ZeroAtInftyContinuousMap.ext
    intro s
    change cubeCurry (𝕜 := 𝕜) n (f+g) t s =
      cubeCurry (𝕜 := 𝕜) n f t s + cubeCurry (𝕜 := 𝕜) n g t s
    simp only [cubeCurry_apply]
    rfl
  map_mul' f g := by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    apply ZeroAtInftyContinuousMap.ext
    intro s
    change cubeCurry (𝕜 := 𝕜) n (f*g) t s =
      cubeCurry (𝕜 := 𝕜) n f t s * cubeCurry (𝕜 := 𝕜) n g t s
    simp only [cubeCurry_apply]
    rfl
  map_smul' c f := by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    apply ZeroAtInftyContinuousMap.ext
    intro s
    change cubeCurry (𝕜 := 𝕜) n (c • f) t s = c • cubeCurry (𝕜 := 𝕜) n f t s
    simp only [cubeCurry_apply]
    rfl
  map_star' f := by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    apply ZeroAtInftyContinuousMap.ext
    intro s
    change cubeCurry (𝕜 := 𝕜) n (star f) t s = star (cubeCurry (𝕜 := 𝕜) n f t s)
    simp only [cubeCurry_apply]
    rfl

end Cubes

section KKCube

open MeyerNest.KKCone

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

def cubeCurryEquivHom (X : Obj.{u} 𝕜 G) (n : ℕ) : EquivHom (X.suspN (n+1)) (X.suspN n).susp where
  toHom := cubeCurryStarHom n
  equivariant g f := by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    apply ZeroAtInftyContinuousMap.ext
    intro s
    change Susp (n+1) X.alg.carrier at f
    change openCube 1 at t
    change openCube n at s
    change cubeCurry (𝕜 := 𝕜) n (suspensionAction X.alg.action (n+1) g f) t s =
      X.alg.action g (cubeCurry (𝕜 := 𝕜) n f t s)
    erw [cubeCurry_apply, cubeCurry_apply]
    rfl

theorem cubeCurryEquivHom_bijective (X : Obj.{u} 𝕜 G) (n : ℕ) :
    Function.Bijective (cubeCurryEquivHom X n).toHom := by
  change Function.Bijective (cubeCurry (𝕜 := 𝕜) (A := X.alg.carrier) n)
  exact cubeCurry_bijective (𝕜 := 𝕜) n

def cubeZeroEquivHom (X : Obj.{u} 𝕜 G) : EquivHom (X.suspN 0) X where
  toHom := ⟨cubeZeroEval,fun _ => rfl⟩
  equivariant _ _ := rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem KK_natural_ofHom {U V : Obj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 G}
    (α : ∀ X, U.obj X ⟶ V.obj X)
    (hn : ∀ {X Y} (f : EquivHom X Y), U.map (ofHom f) ≫ α Y = α X ≫ V.map (ofHom f))
    {X Y : Obj.{u} 𝕜 G} (x : X ⟶ Y) :
    U.map x ≫ α Y = α X ≫ V.map x := by
  obtain ⟨s⟩ := nonempty_skandalisFactorization x
  have hh : U.map s.inv ≫ U.map (ofHom s.θ) = 𝟙 (U.obj X) := by
    rw [← U.map_comp, s.inv_hom, U.map_id]
  calc
    U.map x ≫ α Y = U.map s.inv ≫ U.map (ofHom s.θ) ≫ U.map x ≫ α Y := by
      rw [← Category.assoc (U.map s.inv), hh, Category.id_comp]
    _ = U.map s.inv ≫ U.map (ofHom s.η) ≫ α Y := by
      rw [← Category.assoc (U.map (ofHom s.θ)), ← U.map_comp, s.fac]
    _ = U.map s.inv ≫ α s.src ≫ V.map (ofHom s.η) := by rw [hn]
    _ = U.map s.inv ≫ α s.src ≫ V.map (ofHom s.θ) ≫ V.map x := by
      rw [← V.map_comp, s.fac]
    _ = α X ≫ V.map x := by
      rw [← Category.assoc (α s.src), ← hn s.θ, Category.assoc (U.map (ofHom s.θ)),
        ← Category.assoc (U.map s.inv), hh, Category.id_comp]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem cubeCurry_natural (n : ℕ) {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) :
    (f.suspN (n+1)).comp (cubeCurryEquivHom Y n) =
      (cubeCurryEquivHom X n).comp ((f.suspN n).susp) := by
  apply EquivHom.ext
  intro a
  apply ZeroAtInftyContinuousMap.ext
  intro t
  apply ZeroAtInftyContinuousMap.ext
  intro s
  change Susp (n+1) X.alg.carrier at a
  change openCube 1 at t
  change openCube n at s
  change cubeCurry (𝕜 := 𝕜) n (suspHom f.toHom f.norm_le (n+1) a) t s =
    f.toHom (cubeCurry (𝕜 := 𝕜) n a t s)
  erw [cubeCurry_apply, cubeCurry_apply]
  rfl

def suspensionNCurryIso (n : ℕ) :
    (suspensionN.{u,v} (G := G) (𝕜 := 𝕜) (n+1)) ≅ suspensionN n ⋙ suspension :=
  NatIso.ofComponents (fun X => isoOfBijective (cubeCurryEquivHom X n) (cubeCurryEquivHom_bijective X n)) (by
    apply KK_natural_ofHom
    intro X Y f
    change suspClassesN (n+1) (ofHom f) ≫ ofHom (cubeCurryEquivHom Y n) =
      ofHom (cubeCurryEquivHom X n) ≫ suspClasses (suspClassesN n (ofHom f))
    rw [suspClassesN_ofHom, suspClassesN_ofHom, suspClasses_ofHom, ← ofHom_comp, ← ofHom_comp, cubeCurry_natural])

def suspensionNZeroIso : suspensionN.{u,v} (G := G) (𝕜 := 𝕜) 0 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => isoOfBijective (cubeZeroEquivHom X)
    ⟨cubeZeroEval_isometry.injective,cubeZeroEval_surjective⟩) (by
    apply KK_natural_ofHom
    intro X Y f
    change suspClassesN 0 (ofHom f) ≫ ofHom (cubeZeroEquivHom Y) = ofHom (cubeZeroEquivHom X) ≫ ofHom f
    rw [suspClassesN_ofHom, ← ofHom_comp, ← ofHom_comp]
    congr 1)

def suspensionIterateIso (n : ℕ) :
    suspensionN.{u,v} (G := G) (𝕜 := 𝕜) n ≅ functorIterate suspension n := by
  induction n with
  | zero => exact suspensionNZeroIso
  | succ n ih => exact suspensionNCurryIso n ≪≫ Functor.isoWhiskerRight ih suspension ≪≫
      (functorIterate_succ_right suspension n).symm

theorem suspension_faithful_of_periodicity (n : ℕ)
    (e : suspensionN.{u,v} (G := G) (𝕜 := 𝕜) (n+1) ≅ 𝟭 _) : (suspension.{u,v} (G := G) (𝕜 := 𝕜)).Faithful :=
  faithful_of_iterate_iso_id (suspension.{u,v} (𝕜 := 𝕜) (G := G)) n
    ((suspensionIterateIso.{u,v} (G := G) (𝕜 := 𝕜) (n+1)).symm ≪≫ e)

theorem suspension_full_of_periodicity (n : ℕ)
    (e : suspensionN.{u,v} (G := G) (𝕜 := 𝕜) (n+1) ≅ 𝟭 _) : (suspension.{u,v} (G := G) (𝕜 := 𝕜)).Full :=
  full_of_iterate_iso_id (suspension.{u,v} (𝕜 := 𝕜) (G := G)) n
    ((suspensionIterateIso.{u,v} (G := G) (𝕜 := 𝕜) (n+1)).symm ≪≫ e)

end KKCube

end Bost.KK
