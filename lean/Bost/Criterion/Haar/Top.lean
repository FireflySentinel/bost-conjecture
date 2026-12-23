module

public import Bost.Criterion.Haar.Pullback
public import Bost.Trace.KtopGroup
public import Mathlib.Algebra.Category.Grp.Preadditive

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

variable (X) in
abbrev space (A : Obj.{u} 𝕜 G) := Quot (KtopRel.{u,v,u} 𝕜 X A.alg)

local instance coeff (D : Obj.{u} 𝕜 G) : Fact (IsCStar 𝕜 D.alg.carrier) := ⟨D.admissible.2.1⟩

@[instance_reducible] def group (D : Obj.{u} 𝕜 G) : AddCommGroup (space X D) :=
  ktopGroupOfCStar D.alg

attribute [local instance] group

def stage (Y : CocompactSubspace G X) (D : Obj.{u} 𝕜 G) : (spaceObj 𝕜 Y ⟶ D) →+ space X D :=
  AddMonoidHom.mk' (fun x => Quot.mk _ ⟨Y,x⟩)
    fun x y => (ktopQuotient_add_sameStage (Y := Y) D.alg x y).symm

theorem step (h : Y ≤ W) (x : spaceObj 𝕜 Y ⟶ A) :
    stage Y A x = stage W A (ofHom (restrict h) ≫ x) := by
  obtain ⟨c,rfl⟩ := cls_surjective x
  rw [restrict_class]
  exact Quot.sound ⟨h,c,rfl,rfl⟩

theorem induction {P : space X A → Prop}
    (hp : ∀ (Y : CocompactSubspace G X) (x : spaceObj 𝕜 Y ⟶ A), P (stage Y A x))
    (x : space X A) : P x :=
  Quot.inductionOn x fun ⟨Y,y⟩ => hp Y y

theorem induction₂ {P : space X A → space X A → Prop}
    (hp : ∀ (Y : CocompactSubspace G X) (x y : spaceObj 𝕜 Y ⟶ A), P (stage Y A x) (stage Y A y))
    (x y : space X A) : P x y := by
  refine induction (P := fun z => P z y) ?_ x
  intro Y a
  refine induction (P := P (stage Y A a)) ?_ y
  intro W b
  rw [step (show Y ≤ Y ⊔ W from le_sup_left), step (show W ≤ Y ⊔ W from le_sup_right)]
  exact hp _ _ _

def fromStages {M : Type*} [AddCommGroup M]
    (t : ∀ Y : CocompactSubspace G X, (spaceObj 𝕜 Y ⟶ A) →+ M)
    (ht : ∀ {Y W} (h : Y ≤ W) (x : spaceObj 𝕜 Y ⟶ A),
      t W (ofHom (restrict h) ≫ x) = t Y x) : space X A →+ M := by
  let f : space X A → M := Quot.lift (fun p => t p.1 p.2) (by
    intro p q hp
    obtain ⟨h,c,hp,hq⟩ := hp
    rw [hp,hq]
    have k := ht h (cls (X := spaceObj 𝕜 p.1) (Y := A) c)
    exact k.symm.trans (congrArg (t q.1) (restrict_class (D := A) h c)))
  refine AddMonoidHom.mk' f (induction₂ ?_)
  intro Y x y
  rw [← map_add]
  exact map_add (t Y) x y

theorem fromStages_apply {M : Type*} [AddCommGroup M]
    (t : ∀ Y : CocompactSubspace G X, (spaceObj 𝕜 Y ⟶ A) →+ M)
    (ht : ∀ {Y W} (h : Y ≤ W) (x : spaceObj 𝕜 Y ⟶ A),
      t W (ofHom (restrict h) ≫ x) = t Y x) (x : spaceObj 𝕜 Y ⟶ A) :
    fromStages t ht (stage Y A x) = t Y x := rfl

variable (X)

def map (f : A ⟶ B) : space X A →+ space X B :=
  fromStages (fun Y => AddMonoidHom.mk' (fun x => stage Y B (x ≫ f)) fun x y => by
    rw [Preadditive.add_comp, map_add]) (by
      intro Y W h x
      change stage W B ((ofHom (restrict h) ≫ x) ≫ f) = stage Y B (x ≫ f)
      rw [Category.assoc, ← step h])

theorem map_stage (f : A ⟶ B) {Y : CocompactSubspace G X} (x : spaceObj 𝕜 Y ⟶ A) :
    map X f (stage Y A x) = stage Y B (x ≫ f) := rfl

def functor : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{max (u+1) v} where
  obj D := AddCommGrpCat.of (space X D)
  map f := AddCommGrpCat.ofHom (map X f)
  map_id D := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    change ∀ x : space X D, map X (𝟙 D) x = x
    refine fun x => induction (P := fun z => map X (𝟙 D) z = z) ?_ x
    intro Y a
    rw [map_stage,Category.comp_id]
  map_comp {D E F} f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    change ∀ x : space X D, map X (f ≫ g) x = map X g (map X f x)
    refine fun x => induction (P := fun z => map X (f ≫ g) z = map X g (map X f z)) ?_ x
    intro Y a
    rw [map_stage,map_stage,map_stage,Category.assoc]

instance additive : (functor (𝕜 := 𝕜) (G := G) X).Additive where
  map_add {D E} f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    change ∀ x : space X D, map X (f+g) x = map X f x + map X g x
    refine fun x => induction (P := fun z => map X (f+g) z = map X f z + map X g z) ?_ x
    intro Y a
    rw [map_stage,map_stage,map_stage,Preadditive.comp_add,map_add]

end Top
end Bost.Criterion.Haar
