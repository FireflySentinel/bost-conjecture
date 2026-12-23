module

public import Bost.Criterion.Haar.KSuspension
public import Bost.Criterion.Haar.SuspensionSquare
public import Bost.Criterion.Haar.LiftObj

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK KTheory LocallyCompact.CellBoundary
open scoped Classical unitInterval ZeroAtInfty

universe u v w

section Generic

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] (j : ℤ)
  {D D' E E' : Type w}
  [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]
  [NonUnitalNormedRing D'] [NormedSpace 𝕜 D'] [IsScalarTower 𝕜 D' D'] [SMulCommClass 𝕜 D' D']
  [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
  [NonUnitalNormedRing E'] [NormedSpace 𝕜 E'] [IsScalarTower 𝕜 E' E'] [SMulCommClass 𝕜 E' E']

structure ShiftData (B C : BanachAlgebraObject.{w} 𝕜) (D E : Type w) [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
    [NonUnitalNormedRing E] [NormedSpace 𝕜 E] where
  toD : B.A →ₙₐ[𝕜] D
  ofD : D →ₙₐ[𝕜] B.A
  toE : C.A →ₙₐ[𝕜] E
  ofE : E →ₙₐ[𝕜] C.A
  continuous_toD : Continuous toD
  continuous_ofD : Continuous ofD
  continuous_toE : Continuous toE
  continuous_ofE : Continuous ofE
  ofD_toD : ∀ x, ofD (toD x) = x
  toD_ofD : ∀ x, toD (ofD x) = x
  toE_ofE : ∀ x, toE (ofE x) = x
  ofE_toE : ∀ x, ofE (toE x) = x

variable {B B' C C' : BanachAlgebraObject.{w} 𝕜}

def shiftGen (s : ShiftData B C D E) (i : D →ₙₐ[𝕜] C₀(cubeInterior (Fin 1), E)) (hi : Continuous i) :
    (BanachAlgebraObject.kFunctor.{w} j).obj B ⟶ (BanachAlgebraObject.kFunctor.{w} (j+1)).obj C :=
  AddCommGrpCat.ofHom ((nonUnitalKComparisonMap s.ofE s.continuous_ofE (j+1)).comp
    ((shiftMap j i hi).comp (nonUnitalKComparisonMap s.toD s.continuous_toD j)))

theorem shiftGen_bijective (s : ShiftData B C D E) (i : D →ₙₐ[𝕜] C₀(cubeInterior (Fin 1), E)) (hi : Continuous i)
    (hb : Function.Bijective (nonUnitalKComparisonMap i hi j)) :
    Function.Bijective (shiftGen j s i hi) := by
  have h₁ : Function.Bijective (nonUnitalKComparisonMap s.ofE s.continuous_ofE (j+1)) :=
    Function.bijective_iff_has_inverse.mpr ⟨nonUnitalKComparisonMap s.toE s.continuous_toE (j+1),
      kComparison_inverse (j+1) s.ofE s.toE s.continuous_ofE s.continuous_toE s.toE_ofE,
      kComparison_inverse (j+1) s.toE s.ofE s.continuous_toE s.continuous_ofE s.ofE_toE⟩
  have h₂ := shiftMap_bijective j i hi hb
  have h₃ : Function.Bijective (nonUnitalKComparisonMap s.toD s.continuous_toD j) :=
    Function.bijective_iff_has_inverse.mpr ⟨nonUnitalKComparisonMap s.ofD s.continuous_ofD j,
      kComparison_inverse j s.toD s.ofD s.continuous_toD s.continuous_ofD s.ofD_toD,
      kComparison_inverse j s.ofD s.toD s.continuous_ofD s.continuous_toD s.toD_ofD⟩
  exact h₁.comp (h₂.comp h₃)

omit [NeZero (BottData.c 𝕜)] in
theorem kComparison_square {P Q R S : Type w}
    [NonUnitalNormedRing P] [NormedSpace 𝕜 P] [IsScalarTower 𝕜 P P] [SMulCommClass 𝕜 P P]
    [NonUnitalNormedRing Q] [NormedSpace 𝕜 Q] [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q]
    [NonUnitalNormedRing R] [NormedSpace 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]
    [NonUnitalNormedRing S] [NormedSpace 𝕜 S] [IsScalarTower 𝕜 S S] [SMulCommClass 𝕜 S S]
    (a : P →ₙₐ[𝕜] Q) (ha : Continuous a) (b : Q →ₙₐ[𝕜] S) (hb : Continuous b)
    (c : P →ₙₐ[𝕜] R) (hc : Continuous c) (d : R →ₙₐ[𝕜] S) (hd : Continuous d)
    (e : ∀ x, b (a x) = d (c x)) :
    (nonUnitalKComparisonMap b hb j).comp (nonUnitalKComparisonMap a ha j) =
      (nonUnitalKComparisonMap d hd j).comp (nonUnitalKComparisonMap c hc j) := by
  have h : b.comp a = d.comp c := NonUnitalAlgHom.ext e
  exact (nonUnitalKComparisonMap_comp j a b ha hb (hb.comp ha)).symm.trans
    ((nonUnitalKComparisonMap_congr j h (hb.comp ha) (hd.comp hc)).trans
      (nonUnitalKComparisonMap_comp j c d hc hd (hd.comp hc)))

theorem shiftGen_natural (s : ShiftData B C D E) (s' : ShiftData B' C' D' E')
    (i : D →ₙₐ[𝕜] C₀(cubeInterior (Fin 1), E)) (hi : Continuous i)
    (i' : D' →ₙₐ[𝕜] C₀(cubeInterior (Fin 1), E')) (hi' : Continuous i')
    (g : B ⟶ B') (h : C ⟶ C') (gD : D →ₙₐ[𝕜] D') (hgD : Continuous gD) (hE : E →ₙₐ[𝕜] E')
    (hhE : Continuous hE) (e₁ : ∀ x, s'.toD (g.hom x) = gD (s.toD x))
    (e₂ : i'.comp gD = (suspensionMap hE hhE 1).comp i)
    (e₃ : ∀ x, s'.ofE (hE x) = h.hom (s.ofE x)) :
    (BanachAlgebraObject.kFunctor.{w} j).map g ≫ shiftGen j s' i' hi' =
      shiftGen j s i hi ≫ (BanachAlgebraObject.kFunctor.{w} (j+1)).map h := by
  have h₁ := kComparison_square j g.hom g.continuous s'.toD s'.continuous_toD s.toD s.continuous_toD
    gD hgD e₁
  have h₂ := shiftMap_natural j hE gD i i' hhE hgD hi hi' e₂
  have h₃ := kComparison_square (j+1) hE hhE s'.ofE s'.continuous_ofE s.ofE s.continuous_ofE
    h.hom h.continuous e₃
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
  exact (congrArg (fun t => nonUnitalKComparisonMap s'.ofE s'.continuous_ofE (j+1)
      (shiftMap j i' hi' t)) (DFunLike.congr_fun h₁ x)).trans
    ((congrArg (nonUnitalKComparisonMap s'.ofE s'.continuous_ofE (j+1))
      (DFunLike.congr_fun h₂ (nonUnitalKComparisonMap s.toD s.continuous_toD j x))).trans
    (DFunLike.congr_fun h₃ (shiftMap j i hi
      (nonUnitalKComparisonMap s.toD s.continuous_toD j x))))

def conjMor {C : Type*} [Category C] {P P' Q Q' : C} (a : P = P') (g : P' ⟶ Q') (b : Q = Q') : P ⟶ Q :=
  eqToHom a ≫ g ≫ eqToHom b.symm

theorem conjMor_comp {C : Type*} [Category C] {P P' Q Q' : C} (a : P = P') (g : P' ⟶ Q') (b : Q = Q') :
    conjMor a g b ≫ eqToHom b = eqToHom a ≫ g := by
  rw [conjMor, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem isIso_conjMor {C : Type*} [Category C] {P P' Q Q' : C} (a : P = P') (g : P' ⟶ Q') (b : Q = Q')
    [IsIso g] : IsIso (conjMor a g b) := by
  unfold conjMor
  infer_instance

end Generic

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] (j : ℤ)

def shiftData (A : Obj.{u} 𝕜 G) :
    ShiftData (algebra μ A.susp) (algebra μ A) (GAlgebra.Crossed μ A.susp.alg) (GAlgebra.Crossed μ A.alg) where
  toD := { toFun := fun a => a, map_smul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl,
           map_mul' := fun _ _ => rfl }
  ofD := { toFun := fun a => a, map_smul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl,
           map_mul' := fun _ _ => rfl }
  toE := { toFun := fun a => a, map_smul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl,
           map_mul' := fun _ _ => rfl }
  ofE := { toFun := fun a => a, map_smul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl,
           map_mul' := fun _ _ => rfl }
  continuous_toD := continuous_id
  continuous_ofD := continuous_id
  continuous_toE := continuous_id
  continuous_ofE := continuous_id
  ofD_toD _ := rfl
  toD_ofD _ := rfl
  toE_ofE _ := rfl
  ofE_toE _ := rfl

def cube (A : Obj.{u} 𝕜 G) : GAlgebra.Crossed μ A.susp.alg →ₙₐ[𝕜]
    C₀(cubeInterior (Fin 1), GAlgebra.Crossed μ A.alg) := haarCubeComparison A.alg.action μ 1

omit [T2Space G] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem continuous_cube (A : Obj.{u} 𝕜 G) : Continuous (cube μ A) :=
  continuous_haarCubeComparison A.alg.action μ 1

theorem comp_eqToHom_of_heq {C : Type*} [Category C] {X Y X' Y' : C} (h₁ : X = X') (h₂ : Y = Y')
    (f : X ⟶ Y) (g : X' ⟶ Y') (h : HEq f g) : f ≫ eqToHom h₂ = eqToHom h₁ ≫ g := by
  subst h₁ h₂
  rw [eq_of_heq h, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem lift_map_comp_lift_obj (f : EquivHom X Y) :
    (lift μ j).map (ofHom f) ≫ eqToHom (lift_obj_eq μ j Y) =
      eqToHom (lift_obj_eq μ j X) ≫
        (BanachAlgebraObject.kFunctor.{max u v} j).map (algebraMap μ f) :=
  comp_eqToHom_of_heq _ _ _ _
    (HEq.trans (show HEq ((lift μ j).map (ofHom f)) (liftHom μ j (ofHom f)) by
      unfold liftHom
      exact HEq.rfl) (heq_of_eq (liftHom_ofHom μ j f)))

def shift (A : Obj.{u} 𝕜 G) :
    (lift μ j).obj A.susp ⟶ (lift μ (j+1)).obj A :=
  conjMor (lift_obj_eq μ j A.susp) (shiftGen j (shiftData μ A) (cube μ A) (continuous_cube μ A)) (lift_obj_eq μ (j+1) A)

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor

attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap in
theorem shift_bijective (A : Obj.{u} 𝕜 G) :
    Function.Bijective (shift μ j A) := by
  have := (ConcreteCategory.isIso_iff_bijective _).mpr
    (shiftGen_bijective j (shiftData μ A) (cube μ A) (continuous_cube μ A)
      (haarCubeK_bijective A.alg.action μ 1 j))
  have h : IsIso (shift μ j A) := isIso_conjMor _ _ _
  exact (ConcreteCategory.isIso_iff_bijective _).mp h

theorem shift_comp (A : Obj.{u} 𝕜 G) :
    shift μ j A ≫ eqToHom (lift_obj_eq μ (j+1) A) =
      eqToHom (lift_obj_eq μ j A.susp) ≫ shiftGen j (shiftData μ A) (cube μ A) (continuous_cube μ A) :=
  conjMor_comp _ _ _

theorem shift_natural_hom (f : EquivHom X Y) :
    (lift μ j).map (ofHom f.susp) ≫ shift μ j Y =
      shift μ j X ≫ (lift μ (j+1)).map (ofHom f) := by
  refine (cancel_mono (eqToHom (lift_obj_eq μ (j+1) Y))).mp ?_
  have e := shiftGen_natural j (shiftData μ X) (shiftData μ Y) (cube μ X) (continuous_cube μ X)
    (cube μ Y) (continuous_cube μ Y) (algebraMap μ f.susp) (algebraMap μ f)
    (crossed μ f.susp) (continuous_crossed μ f.susp) (crossed μ f) (continuous_crossed μ f)
    (fun _ => rfl) (cube_square μ f) (fun _ => rfl)
  rw [Category.assoc, shift_comp, ← Category.assoc, lift_map_comp_lift_obj, Category.assoc, e,
    Category.assoc, lift_map_comp_lift_obj, ← Category.assoc (shift μ j X), shift_comp, Category.assoc]

def shiftApp (A : Obj.{u} 𝕜 G) :
    (suspension ⋙ lift μ j).obj A ⟶ (lift μ (j+1)).obj A := by
  have h := shift μ j A
  exact h

attribute [local irreducible] shift in
theorem shift_natural (f : X ⟶ Y) :
    (suspension ⋙ lift μ j).map f ≫ shiftApp μ j Y =
      shiftApp μ j X ≫ (lift μ (j+1)).map f := by
  refine Criterion.naturality (U := suspension ⋙ lift μ j) (V := lift μ (j+1))
    (shiftApp μ j) ?_ f
  intro A B a
  have e := congrArg (fun t : A.susp ⟶ B.susp => (lift μ j).map t ≫ shift μ j B)
    (suspension_map_ofHom a)
  have h := e.trans (shift_natural_hom μ j a)
  exact h

end Bost.Criterion.Haar
