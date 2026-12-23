module

public import Bost.Criterion.Simplicial.InducedSuspension
public import Bost.Criterion.Simplicial.StableMap
public import Bost.Criterion.Simplicial.Theory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]

local instance inducedStabLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedStabSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

theorem exists_shiftFunctorAdd'_app_inv_eq_eqToHom {C : Type u} [Category.{v} C] [HasShift C ℤ] (X : C)
    (a b c : ℤ) (h : a + b = c) (q : shiftFunctor C (a+b) = shiftFunctor C a ⋙ shiftFunctor C b)
    (hq : shiftFunctorAdd C a b = eqToIso q) :
    ∃ e : (X⟦a⟧)⟦b⟧ = X⟦c⟧, ((shiftFunctorAdd' C a b c h).app X).inv = eqToHom e := by
  subst h
  refine ⟨(Functor.congr_obj q X).symm,?_⟩
  rw [Iso.app_inv,shiftFunctorAdd'_eq_shiftFunctorAdd,hq,eqToIso.inv,eqToHom_app]

theorem coefficientShift_inv_eqToHom {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] (B : Obj.{max u v} ℂ G) (j : ℤ) :
    ∃ h : (coefficient B j)⟦(1 : ℤ)⟧ = coefficient B (j+1), (coefficientShift B j).inv = eqToHom h :=
  exists_shiftFunctorAdd'_app_inv_eq_eqToHom (C := Stabilized.{max u v,v} (G := G)) (stab.obj B) j 1 (j+1) rfl
    (Stable.shiftStab_add _ j 1) (Stable.shiftFunctorAdd_stab _ j 1)

theorem map_eq_eqToHom_of_eq {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) {x y : C}
    (f : x ⟶ y) (h : x = y) (e : f = eqToHom h) : F.map f = eqToHom (congrArg F.obj h) := by
  subst h e
  exact F.map_id _

theorem square_of_eq_eqToHom {D : Type u} [Category.{v} D] {A B C E : D} (f : A ⟶ B) (k : B ⟶ C) (l : A ⟶ E)
    (g : E ⟶ C) (h₁ : A = B) (e₁ : f = eqToHom h₁) (h₂ : B = C) (e₂ : k = eqToHom h₂) (h₃ : A = E)
    (e₃ : l = eqToHom h₃) (h₄ : E = C) (e₄ : g = eqToHom h₄) : f ≫ k = l ≫ g := by
  subst e₁ e₂ e₃ e₄
  rw [eqToHom_trans,eqToHom_trans]

section Stable

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

abbrev indStab : Stabilized.{max u v,v} (G := H) ⥤ Stabilized.{max u v,v} (G := G) :=
  Stable.map (ClosedInduction.indFunctor.{u,v} H μ) (indSuspNatIso.{u,v} H μ)

theorem indStab_ofHom {A B : Obj.{max u v} ℂ H} (f : EquivHom A B) :
    (indStab.{u,v} H μ).map (stab.map (ofHom f)) = stab.map (ofHom (indHom H f)) :=
  (Stable.map_incl (ClosedInduction.indFunctor H μ) (indSuspNatIso H μ) 0 (ofHom f)).trans
    (congrArg stab.map (ClosedInduction.indFunctor_ofHom H μ f))

theorem stage_square {A A' : Obj.{max u v} ℂ H} {P P' : Obj.{max u v} ℂ G}
    (p : EquivHom P (A.ind H)) (p' : EquivHom P' (A'.ind H)) (r : EquivHom A A')
    (r' : EquivHom P P') (k : r'.comp p' = p.comp (indHom H r))
    {M : Stabilized.{max u v,v} (G := H)} (a : stab.obj A' ⟶ M) :
    stab.map (ofHom p) ≫ (indStab.{u,v} H μ).map (stab.map (ofHom r) ≫ a) =
      stab.map (ofHom r') ≫ stab.map (ofHom p') ≫ (indStab.{u,v} H μ).map a := by
  have w : (stab.{max u v,v} (G := G)).map (ofHom p) ≫ stab.map (ofHom (indHom H r)) =
      stab.map (ofHom r') ≫ stab.map (ofHom p') :=
    (stab.map_comp _ _).symm.trans ((congrArg stab.map ((ofHom_comp _ _).symm.trans
      ((congrArg ofHom k.symm).trans (ofHom_comp _ _)))).trans (stab.map_comp _ _))
  refine (congrArg (stab.map (ofHom p) ≫ ·) (((indStab.{u,v} H μ).map_comp _ _).trans
    (congrArg (· ≫ (indStab.{u,v} H μ).map a) (indStab_ofHom H μ r)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (indStab.{u,v} H μ).map a) w).trans (Category.assoc _ _ _))

theorem indStab_coefficient (B : Obj.{max u v} ℂ H) (j : ℤ) :
    (indStab.{u,v} H μ).obj (coefficient B j) = coefficient (B.ind H) j := by
  change (indStab.{u,v} H μ).obj ((shiftFunctor _ j).obj (stab.obj B)) =
    (shiftFunctor _ j).obj (stab.obj (B.ind H))
  rw [Stable.shiftFunctor_eq,Stable.shiftFunctor_eq]
  rfl

def indCoefficient (B : Obj.{max u v} ℂ H) (j : ℤ) :
    (indStab.{u,v} H μ).obj (coefficient B j) ≅ coefficient (B.ind H) j :=
  eqToIso (indStab_coefficient H μ B j)

theorem indCoefficient_hom (B : Obj.{max u v} ℂ H) (j : ℤ) :
    (indCoefficient H μ B j).hom = eqToHom (indStab_coefficient H μ B j) :=
  (congrArg Iso.hom (show indCoefficient H μ B j = eqToIso (indStab_coefficient H μ B j) from rfl)).trans
    (eqToIso.hom _)

theorem indStab_map_eqToHom {x y : Stabilized.{max u v,v} (G := H)} (f : x ⟶ y) (h : x = y) (e : f = eqToHom h) :
    (indStab.{u,v} H μ).map f = eqToHom (congrArg (indStab.{u,v} H μ).obj h) :=
  map_eq_eqToHom_of_eq (indStab.{u,v} H μ) f h e

theorem indStab_coefficientShift (B : Obj.{max u v} ℂ H) (j : ℤ) :
    (indStab.{u,v} H μ).map (coefficientShift B j).inv ≫ (indCoefficient H μ B (j+1)).hom =
      (indCoefficient H μ B j).hom⟦(1 : ℤ)⟧' ≫ (coefficientShift (B.ind H) j).inv := by
  obtain ⟨hf,ef⟩ := coefficientShift_inv_eqToHom.{u,v} B j
  obtain ⟨hg,eg⟩ := coefficientShift_inv_eqToHom.{u,v} (B.ind H) j
  exact square_of_eq_eqToHom _ _ _ _ _ (indStab_map_eqToHom H μ (coefficientShift B j).inv hf ef) _
    (indCoefficient_hom H μ B (j+1)) _
    (map_eq_eqToHom_of_eq (shiftFunctor (Stabilized.{max u v,v} (G := G)) (1 : ℤ)) _ _
      (indCoefficient_hom H μ B j)) hg eg

private theorem boundary_of_square {D : Type u} [Category.{v} D] (T : D ⥤ D) {Y₁ Y₂ A B P Q W W' : D} (b : Y₁ ⟶ A)
    (c : Y₂ ⟶ P) (t : A ⟶ T.obj P) (tG : Y₁ ⟶ T.obj Y₂) (y : P ⟶ Q) (e : T.obj Q ⟶ B) (k' : B ⟶ W')
    (k : Q ⟶ W) (g : T.obj W ⟶ W') (f : A ⟶ B) (m : f = (t ≫ T.map y) ≫ e) (s : e ≫ k' = T.map k ≫ g)
    (z : b ≫ t = tG ≫ T.map c) : (b ≫ f) ≫ k' = (tG ≫ T.map ((c ≫ y) ≫ k)) ≫ g := by
  subst m
  simp only [Category.assoc,Functor.map_comp]
  rw [s,reassoc_of% z]

private theorem indStab_boundary {Z Z' : Stabilized.{max u v,v} (G := H)} {W W' : Stabilized.{max u v,v} (G := G)}
    (e : Z⟦(1 : ℤ)⟧ ⟶ Z') (k₀ : (indStab.{u,v} H μ).obj Z ⟶ W) (k₁ : (indStab.{u,v} H μ).obj Z' ⟶ W')
    (g : W⟦(1 : ℤ)⟧ ⟶ W') (s : (indStab.{u,v} H μ).map e ≫ k₁ = k₀⟦(1 : ℤ)⟧' ≫ g)
    {X₁ X₂ : Stabilized.{max u v,v} (G := H)} {Y₁ Y₂ : Stabilized.{max u v,v} (G := G)}
    (b : Y₁ ⟶ (indStab.{u,v} H μ).obj X₁) (c : Y₂ ⟶ (indStab.{u,v} H μ).obj X₂) (tH : X₁ ⟶ X₂⟦(1 : ℤ)⟧)
    (tG : Y₁ ⟶ Y₂⟦(1 : ℤ)⟧) (k : b ≫ (indStab.{u,v} H μ).map tH = tG ≫ c⟦(1 : ℤ)⟧') (y : X₂ ⟶ Z) :
    (b ≫ (indStab.{u,v} H μ).map ((tH ≫ y⟦(1 : ℤ)⟧') ≫ e)) ≫ k₁ =
      (tG ≫ ((c ≫ (indStab.{u,v} H μ).map y) ≫ k₀)⟦(1 : ℤ)⟧') ≫ g :=
  boundary_of_square (shiftFunctor (Stabilized.{max u v,v} (G := G)) (1 : ℤ)) b _ _ tG _ _ _ _ _ _
    (((indStab.{u,v} H μ).map_comp _ _).trans (congrArg (· ≫ (indStab.{u,v} H μ).map e)
      (((indStab.{u,v} H μ).map_comp _ _).trans (congrArg ((indStab.{u,v} H μ).map tH ≫ ·)
        (Stable.map_shift (ClosedInduction.indFunctor H μ) (indSuspNatIso H μ) y 1)))))
    s k

theorem stage_boundary {X₁ X₂ : Stabilized.{max u v,v} (G := H)}
    {Y₁ Y₂ : Stabilized.{max u v,v} (G := G)} (b : Y₁ ⟶ (indStab.{u,v} H μ).obj X₁)
    (c : Y₂ ⟶ (indStab.{u,v} H μ).obj X₂) (tH : X₁ ⟶ X₂⟦(1 : ℤ)⟧) (tG : Y₁ ⟶ Y₂⟦(1 : ℤ)⟧)
    (k : b ≫ (indStab.{u,v} H μ).map tH = tG ≫ c⟦(1 : ℤ)⟧')
    {B : Obj.{max u v} ℂ H} (j : ℤ) (y : X₂ ⟶ coefficient B j) :
    (b ≫ (indStab.{u,v} H μ).map ((tH ≫ y⟦(1 : ℤ)⟧') ≫ (coefficientShift B j).inv)) ≫
        (indCoefficient H μ B (j+1)).hom =
      (tG ≫ ((c ≫ (indStab.{u,v} H μ).map y) ≫ (indCoefficient H μ B j).hom)⟦(1 : ℤ)⟧') ≫
        (coefficientShift (B.ind H) j).inv := by
  have s := indStab_coefficientShift.{u,v} H μ B j
  obtain ⟨hf,ef⟩ := coefficientShift_inv_eqToHom.{u,v} B j
  obtain ⟨hg,eg⟩ := coefficientShift_inv_eqToHom.{u,v} (B.ind H) j
  rw [ef,eg,indCoefficient_hom,indCoefficient_hom] at s ⊢
  exact indStab_boundary H μ _ _ _ _ s b c tH tG k y

theorem indStab_coneBoundary {A Q : Obj.{max u v} ℂ H} (q : EquivHom A Q) :
    (indStab.{u,v} H μ).map (coneBoundary q) =
      coneBoundary (indHom H q) ≫ (stab.map (ofHom (KKCone.symmOfBijective (indConeHom H q)
        (indConeCurry_bijective H q))))⟦(1 : ℤ)⟧' := by
  let F := indStab.{u,v} H μ
  let σ := indSuspNatIso.{u,v} H μ
  let e := KKCone.isoOfBijective (indConeHom H q) (indConeCurry_bijective H q)
  have k : (indSuspHom H Q).comp (KKCone.incl (indHom H q)) =
      (indHom H (KKCone.incl q)).comp (indConeHom H q) := by
    refine EquivHom.ext fun a => Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
    · exact Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
    · refine Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)
      change (Cone.interior (show C₀(openCube 1,(Q.ind H).alg.carrier) from
          (indSuspHom H Q).toHom a) t).val g =
        Cone.interior (show C₀(openCube 1,Q.alg.carrier) from a.val g) t
      rw [Cone.interior_apply',Cone.interior_apply']
      split_ifs with h
      · exact indSuspHom_apply H Q a ⟨_,h⟩ g
      · rfl
  have m : σ.inv.app Q ≫ ofHom (indHom H (KKCone.incl q)) =
      ofHom (KKCone.incl (indHom H q)) ≫ e.inv := by
    refine (Iso.inv_comp_eq (indSuspApp.{u,v} H μ Q)).mpr ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine (Iso.eq_comp_inv e).mpr ?_
    change ofHom (indHom H (KKCone.incl q)) ≫ ofHom (indConeHom H q) =
      ofHom (indSuspHom H Q) ≫ ofHom (KKCone.incl (indHom H q))
    rw [← ofHom_comp,← ofHom_comp,k]
  have a : F.map (suspensionShift Q).hom =
      (suspensionShift (Q.ind H)).hom ≫ (stab.map (σ.inv.app Q))⟦(1 : ℤ)⟧' := by
    have s : (stab.map (σ.inv.app Q))⟦(1 : ℤ)⟧' =
        (Stable.incl (KK.suspension : Obj.{max u v} ℂ G ⥤ _) (0-1)).map (σ.inv.app Q) :=
      Stable.shift_homOf₀ _ _ (by simp) 1
    exact (Stable.map_susp (ClosedInduction.indFunctor H μ) σ Q 0 (0-1) (by simp)).trans
      (congrArg ((suspensionShift (Q.ind H)).hom ≫ ·) s.symm)
  let y := (stab.{max u v,v} (G := H)).map (ofHom (KKCone.incl q))
  let z := (stab.{max u v,v} (G := G)).map (ofHom (indHom H (KKCone.incl q)))
  have b : F.map ((-y)⟦(1 : ℤ)⟧') = (-z)⟦(1 : ℤ)⟧' := by
    have w : F.map (-y) = -z :=
      (Functor.map_neg F).trans (congrArg Neg.neg (indStab_ofHom H μ (KKCone.incl q)))
    exact (Stable.map_shift (ClosedInduction.indFunctor H μ) (indSuspNatIso H μ) (-y) 1).trans
      (congrArg (shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map w)
  have c : stab.map (σ.inv.app Q) ≫ (-z) =
      (-((stab.{max u v,v} (G := G)).map (ofHom (KKCone.incl (indHom H q))))) ≫
        stab.map e.inv := by
    refine (Preadditive.comp_neg _ _).trans (Eq.trans (congrArg Neg.neg ?_)
      (Preadditive.neg_comp _ _).symm)
    exact (stab.map_comp _ _).symm.trans ((congrArg stab.map m).trans (stab.map_comp _ _))
  change F.map ((suspensionShift Q).hom ≫ (-(stab.map (ofHom (KKCone.incl q))))⟦(1 : ℤ)⟧') =
    ((suspensionShift (Q.ind H)).hom ≫
      (-(stab.map (ofHom (KKCone.incl (indHom H q)))))⟦(1 : ℤ)⟧') ≫ (stab.map e.inv)⟦(1 : ℤ)⟧'
  refine (F.map_comp _ _).trans ((congrArg₂ (· ≫ ·) a b).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg ((suspensionShift (Q.ind H)).hom ≫ ·) ?_
  exact ((shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map_comp _ _).symm.trans
    ((congrArg (shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map c).trans
      ((shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map_comp _ _))

end Stable

end Bost.Simplicial
