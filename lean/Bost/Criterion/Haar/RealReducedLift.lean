module

public import Bost.Criterion.Haar.RealReducedLiftCore
public import Bost.Criterion.Haar.Assembly
public import Bost.Criterion.Naturality
public import Bost.Criterion.Haar.RealComparisonK

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK Statement Analytic

universe u v a b

section Transport

universe w

def kRead {C : BanachAlgebraObject.{w} ℝ} {E : Type w} [NonUnitalNormedRing E] [NormedSpace ℝ E]
    [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [BottData ℝ] [NeZero (BottData.d ℝ)] (j : ℤ)
    (b : C.A →ₙₐ[ℝ] E) (hb : Continuous b) :
    ↑((BanachAlgebraObject.kFunctor j).obj C) →+ NonUnitalK ℝ (I := E) j :=
  nonUnitalKComparisonMap b hb j

private theorem kFunctor_map_apply [BottData ℝ] [NeZero (BottData.d ℝ)] (j : ℤ)
    {B C : BanachAlgebraObject.{w} ℝ} (g : B ⟶ C)
    (x : ↑((BanachAlgebraObject.kFunctor j).obj B)) :
    ((BanachAlgebraObject.kFunctor j).map g).hom x =
      (nonUnitalKComparisonMap g.hom g.continuous j x :
        ↑((BanachAlgebraObject.kFunctor j).obj C)) := rfl

private theorem kBijective_of_isometry_comp [BottData ℝ] [NeZero (BottData.d ℝ)] {A B C : Type*}
    [NonUnitalNormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [NonUnitalNormedRing B] [NormedSpace ℝ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [NonUnitalNormedRing C] [NormedSpace ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
    (j : ℤ) (g : A →ₙₐ[ℝ] B) (hg : Continuous g) (e : B →ₙₐ[ℝ] C) (he : Isometry e)
    (hs : Function.Surjective e) (f : A →ₙₐ[ℝ] C) (hf : Continuous f) (hfg : e.comp g = f)
    (h : Function.Bijective (nonUnitalKComparisonMap g hg j)) :
    Function.Bijective (nonUnitalKComparisonMap f hf j) := by
  have hc := nonUnitalKComparisonMap_comp j g e hg he.continuous (he.continuous.comp hg)
  rw [← nonUnitalKComparisonMap_congr j hfg (he.continuous.comp hg) hf, hc]
  exact (nonUnitalKComparisonMap_bijective e he.isEmbedding hs he.continuous j).comp h

private theorem transport_square {D : Type*} [Category D] {A A' B B' K K' : D} (p : B = K)
    (q : B' = K') (a : A ⟶ A') (c : A ⟶ K) (c' : A' ⟶ K') (b : B ⟶ B') (g : K ⟶ K')
    (s : a ≫ c' = c ≫ g) (t : eqToHom p.symm ≫ b = g ≫ eqToHom q.symm) :
    a ≫ c' ≫ eqToHom q.symm = (c ≫ eqToHom p.symm) ≫ b := by
  subst p q
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at t ⊢
  rw [t]
  exact s

private theorem transport_bijective {D K U : AddCommGrpCat.{w}} (p : D = K) (g : U ⟶ K)
    (hg : Function.Bijective g) : Function.Bijective (g ≫ eqToHom p.symm) :=
  (ConcreteCategory.bijective_of_isIso (eqToHom p.symm)).comp hg

end Transport

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
local instance realReducedNaturalityD : NeZero (BottData.d ℝ) := ⟨by decide⟩
local instance realReducedNaturalityC : NeZero (BottData.c ℝ) := ⟨by decide⟩

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.nonUnitalKComparisonMap HomotopyGroup.commGroup

abbrev liftedRealL1 (j : ℤ) : Obj.{u} ℝ G ⥤ AddCommGrpCat.{max (u + 1) v} :=
  lift μ j ⋙ AddCommGrpCat.uliftFunctor.{u + 1}

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem realReducedLift_obj_eq (j : ℤ) (X : Obj.{u} ℝ G) :
    (realReducedLift μ j).obj X =
      (BanachAlgebraObject.kFunctor.{max (u + 1) v} j).obj (regularReducedAlgebra μ X) := rfl

def crossedRead (j : ℤ) (X : Obj.{u} ℝ G) :
    (BanachAlgebraObject.kFunctor.{max u v} j).obj (algebra μ X) →+
      NonUnitalK ℝ (I := GAlgebra.Crossed μ X.alg) j :=
  kRead.{max u v} (C := algebra μ X) j (toCrossed μ X.alg X.admissible)
    (continuous_toCrossed μ X.alg X.admissible)

omit [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular] in
theorem crossedRead_map (j : ℤ) {X Y : Obj.{u} ℝ G} (f : EquivHom X Y)
    (w : (BanachAlgebraObject.kFunctor.{max u v} j).obj (algebra μ X)) :
    crossedRead μ j Y (((BanachAlgebraObject.kFunctor j).map (algebraMap μ f)).hom w) =
      nonUnitalKComparisonMap (crossed μ f) (continuous_crossed μ f) j (crossedRead μ j X w) := by
  have e : (toCrossed μ Y.alg Y.admissible).comp (algebraMap μ f).hom =
      (crossed μ f).comp (toCrossed μ X.alg X.admissible) := NonUnitalAlgHom.ext fun _ => rfl
  have c₁ := nonUnitalKComparisonMap_comp j (algebraMap μ f).hom
    (toCrossed μ Y.alg Y.admissible) (algebraMap μ f).continuous
    (continuous_toCrossed μ Y.alg Y.admissible)
    ((continuous_toCrossed μ Y.alg Y.admissible).comp (algebraMap μ f).continuous)
  have c₂ := nonUnitalKComparisonMap_comp j (toCrossed μ X.alg X.admissible) (crossed μ f)
    (continuous_toCrossed μ X.alg X.admissible) (continuous_crossed μ f)
    ((continuous_crossed μ f).comp (continuous_toCrossed μ X.alg X.admissible))
  exact DFunLike.congr_fun (c₁.symm.trans ((nonUnitalKComparisonMap_congr j e
    ((continuous_toCrossed μ Y.alg Y.admissible).comp (algebraMap μ f).continuous)
    ((continuous_crossed μ f).comp (continuous_toCrossed μ X.alg X.admissible))).trans c₂)) w

def liftCrossed (j : ℤ) (X : Obj.{u} ℝ G) :
    (lift μ j).obj X →+ NonUnitalK ℝ (I := GAlgebra.Crossed μ X.alg) j :=
  (crossedRead μ j X).comp (eqToHom (lift_obj_eq μ j X)).hom

omit [μ.InnerRegular] in
attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem liftCrossed_map (j : ℤ) {X Y : Obj.{u} ℝ G} (f : EquivHom X Y)
    (y : (lift.{u,v} (𝕜 := ℝ) μ j).obj X) :
    liftCrossed μ j Y ((lift μ j).map (ofHom f) y) =
      nonUnitalKComparisonMap (crossed μ f) (continuous_crossed μ f) j (liftCrossed μ j X y) := by
  have h : eqToHom (lift_obj_eq μ j X).symm ≫ (lift μ j).map (ofHom f) ≫
      eqToHom (lift_obj_eq μ j Y) = (BanachAlgebraObject.kFunctor j).map (algebraMap μ f) :=
    (Category.id_comp _).trans ((Category.comp_id _).trans (liftHom_ofHom μ j f))
  have h₁ := hom_eqToHom_conj (lift_obj_eq μ j X) (lift_obj_eq μ j Y) ((lift μ j).map (ofHom f))
    ((BanachAlgebraObject.kFunctor j).map (algebraMap μ f)) h
    ((eqToHom (lift_obj_eq μ j X)).hom y)
  have h₂ : (eqToHom (lift_obj_eq μ j X).symm).hom ((eqToHom (lift_obj_eq μ j X)).hom y) = y :=
    hom_eqToHom_cancel (lift_obj_eq μ j X).symm y
  rw [h₂] at h₁
  have h₃ := (congrArg (eqToHom (lift_obj_eq μ j Y)).hom h₁).trans
    (hom_eqToHom_cancel (lift_obj_eq μ j Y) _)
  exact (congrArg (crossedRead μ j Y) h₃).trans (crossedRead_map μ j f _)

def toReducedObj (X : Obj.{u} ℝ G) :
    GAlgebra.Crossed μ X.alg →ₙₐ[ℝ] (regularReducedAlgebra.{u,v} μ X).A :=
  (toReduced μ X.alg).toNonUnitalAlgHom

theorem continuous_toReducedObj (X : Obj.{u} ℝ G) : Continuous (toReducedObj μ X) :=
  continuous_toReduced μ X.alg

def reducedIdentity (X : Obj.{u} ℝ G) :
    Reduced μ X.alg →ₙₐ[ℝ] (regularReducedAlgebra.{u,v} μ X).A where
  toFun a := a
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem isometry_reducedIdentity (X : Obj.{u} ℝ G) : Isometry (reducedIdentity μ X) :=
  Isometry.of_dist_eq fun _ _ => rfl

def reducedCompare (j : ℤ) (X : Obj.{u} ℝ G) :
    (lift μ j).obj X →+
      (BanachAlgebraObject.kFunctor.{max (u + 1) v} j).obj (regularReducedAlgebra μ X) :=
  (show NonUnitalK ℝ (I := GAlgebra.Crossed μ X.alg) j →+
      (BanachAlgebraObject.kFunctor.{max (u + 1) v} j).obj (regularReducedAlgebra μ X) from
    nonUnitalKComparisonMap (toReducedObj μ X) (continuous_toReducedObj μ X) j).comp
    (liftCrossed μ j X)

theorem toReducedObj_natural {X Y : Obj.{u} ℝ G} (f : EquivHom X Y) :
    (toReducedObj μ Y).comp (crossed μ f) =
      (regularReducedAlgebraMap μ f).hom.comp (toReducedObj μ X) :=
  NonUnitalAlgHom.ext fun x => (regularReducedCrossed_apply μ f x).symm

theorem reducedCompare_natural (j : ℤ) {X Y : Obj.{u} ℝ G} (f : EquivHom X Y)
    (y : (lift.{u,v} (𝕜 := ℝ) μ j).obj X) :
    reducedCompare μ j Y ((lift μ j).map (ofHom f) y) =
      ((BanachAlgebraObject.kFunctor j).map (regularReducedAlgebraMap μ f)).hom
        (reducedCompare μ j X y) := by
  have hK := nonUnitalKComparisonMap_natural (𝕜 := ℝ) j (crossed μ f)
    (regularReducedAlgebraMap μ f).hom (toReducedObj μ X) (toReducedObj μ Y)
    (continuous_crossed μ f) (regularReducedAlgebraMap μ f).continuous
    (continuous_toReducedObj μ X) (continuous_toReducedObj μ Y) (toReducedObj_natural μ f)
  have h := (congrArg (nonUnitalKComparisonMap (toReducedObj μ Y)
      (continuous_toReducedObj μ Y) j) (liftCrossed_map μ j f y)).trans
    (DFunLike.congr_fun hK (liftCrossed μ j X y))
  exact h

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
def realReducedComparisonApp (j : ℤ) (X : Obj.{u} ℝ G) :
    (liftedRealL1 μ j).obj X ⟶ (realReducedLift μ j).obj X :=
  AddCommGrpCat.ofHom ((reducedCompare μ j X).comp
      (AddEquiv.ulift.{max u v, u + 1} (α := (lift μ j).obj X)).toAddMonoidHom) ≫
    eqToHom (realReducedLift_obj_eq μ j X).symm

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem realReducedComparison_hom (j : ℤ) {X Y : Obj.{u} ℝ G} (f : EquivHom X Y) :
    (liftedRealL1 μ j).map (ofHom f) ≫ realReducedComparisonApp μ j Y =
      realReducedComparisonApp μ j X ≫ (realReducedLift μ j).map (ofHom f) := by
  have h : eqToHom (realReducedLift_obj_eq μ j X).symm ≫ (realReducedLift μ j).map (ofHom f) ≫
      eqToHom (realReducedLift_obj_eq μ j Y) =
        (BanachAlgebraObject.kFunctor j).map (regularReducedAlgebraMap μ f) :=
    (Category.id_comp _).trans ((Category.comp_id _).trans (realReducedLift_hom μ j f))
  have t : eqToHom (realReducedLift_obj_eq μ j X).symm ≫ (realReducedLift μ j).map (ofHom f) =
      (BanachAlgebraObject.kFunctor j).map (regularReducedAlgebraMap μ f) ≫
        eqToHom (realReducedLift_obj_eq μ j Y).symm :=
    (comp_eqToHom_iff (realReducedLift_obj_eq μ j Y) _ _).mp ((Category.assoc _ _ _).trans h)
  have s : (liftedRealL1 μ j).map (ofHom f) ≫
        AddCommGrpCat.ofHom ((reducedCompare μ j Y).comp
          (AddEquiv.ulift.{max u v, u + 1} (α := (lift μ j).obj Y)).toAddMonoidHom) =
      AddCommGrpCat.ofHom ((reducedCompare μ j X).comp
          (AddEquiv.ulift.{max u v, u + 1} (α := (lift μ j).obj X)).toAddMonoidHom) ≫
        (BanachAlgebraObject.kFunctor j).map (regularReducedAlgebraMap μ f) :=
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => reducedCompare_natural μ j f x.down)
  exact transport_square (realReducedLift_obj_eq μ j X) (realReducedLift_obj_eq μ j Y)
    _ _ _ _ _ s t

omit [μ.InnerRegular] in
theorem liftCrossed_bijective (j : ℤ) (X : Obj.{u} ℝ G) :
    Function.Bijective (liftCrossed μ j X) := by
  have h : Function.Bijective (crossedRead μ j X) :=
    nonUnitalKComparisonMap_bijective (toCrossed μ X.alg X.admissible)
      (Isometry.of_dist_eq (f := toCrossed μ X.alg X.admissible) fun _ _ => rfl).isEmbedding
      (fun a => ⟨a, rfl⟩) (continuous_toCrossed μ X.alg X.admissible) j
  exact h.comp (ConcreteCategory.bijective_of_isIso (eqToHom (lift_obj_eq μ j X)))

theorem realReducedComparisonApp_bijective (j : ℤ) (X : Obj.{u} ℝ G)
    (h : Function.Bijective (regularReducedComparisonK μ X.alg j)) :
    Function.Bijective (realReducedComparisonApp μ j X) := by
  have h' : Function.Bijective (nonUnitalKComparisonMap (toReduced μ X.alg).toNonUnitalAlgHom
      (continuous_toReduced μ X.alg) j) := by
    unfold regularReducedComparisonK at h
    exact h
  have h₁ : Function.Bijective (nonUnitalKComparisonMap (toReducedObj μ X)
      (continuous_toReducedObj μ X) j) :=
    kBijective_of_isometry_comp j (toReduced μ X.alg).toNonUnitalAlgHom
      (continuous_toReduced μ X.alg) (reducedIdentity μ X) (isometry_reducedIdentity μ X)
      (fun a => ⟨a, rfl⟩) (toReducedObj μ X) (continuous_toReducedObj μ X)
      (NonUnitalAlgHom.ext fun _ => rfl) h'
  have h₄ := Function.Bijective.comp h₁ (liftCrossed_bijective μ j X)
  exact transport_bijective (realReducedLift_obj_eq μ j X) _
    (h₄.comp (AddEquiv.ulift.{max u v, u + 1} (α := (lift μ j).obj X)).bijective)

def realReducedComparisonNat (j : ℤ) : liftedRealL1.{u,v} μ j ⟶ realReducedLift μ j where
  app := realReducedComparisonApp μ j
  naturality _ _ x := Criterion.naturality (realReducedComparisonApp μ j)
    (realReducedComparison_hom μ j) x

end Bost.Criterion.Haar
