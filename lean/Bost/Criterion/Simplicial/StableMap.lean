module

public import Bost.MeyerNest.Stable

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.MeyerNest.Stable

universe u v

variable {K K' : Type u} [Category.{v} K] [Preadditive K] [Category.{v} K'] [Preadditive K']
  {S : K ⥤ K} [S.Additive] {S' : K' ⥤ K'} [S'.Additive] (F : K ⥤ K') [F.Additive]
  (σ : S ⋙ F ≅ F ⋙ S')

def iterIsoMap (A : K) : ∀ a, F.obj (iterObj S a A) ≅ iterObj S' a (F.obj A)
  | 0 => Iso.refl _
  | a+1 => σ.app (iterObj S a A) ≪≫ S'.mapIso (iterIsoMap A a)

def conjMap {A B : K} {a b : ℕ} (x : iterObj S a A ⟶ iterObj S b B) :
    iterObj S' a (F.obj A) ⟶ iterObj S' b (F.obj B) :=
  (iterIsoMap F σ A a).inv ≫ F.map x ≫ (iterIsoMap F σ B b).hom

def conjHom (A B : K) (a b : ℕ) :
    (iterObj S a A ⟶ iterObj S b B) →+ (iterObj S' a (F.obj A) ⟶ iterObj S' b (F.obj B)) :=
  AddMonoidHom.mk' (conjMap F σ) fun x y => by
    unfold conjMap
    rw [Functor.map_add,Preadditive.add_comp,Preadditive.comp_add]

omit [Preadditive K] [Preadditive K'] [S.Additive] [S'.Additive] [F.Additive] in
theorem conjMap_lift {A B : K} {a b : ℕ} (x : iterObj S a A ⟶ iterObj S b B) (k : ℕ) :
    conjMap F σ (liftHom S k x) = liftHom S' k (conjMap F σ x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (S'.map (iterIsoMap F σ A (a+k)).inv ≫ σ.inv.app (iterObj S (a+k) A)) ≫
        (S ⋙ F).map (liftHom S k x) ≫
        σ.hom.app (iterObj S (b+k) B) ≫ S'.map (iterIsoMap F σ B (b+k)).hom =
      S'.map (liftHom S' k (conjMap F σ x))
    rw [← ih]
    unfold conjMap
    rw [S'.map_comp,S'.map_comp,Category.assoc]
    refine congrArg (S'.map (iterIsoMap F σ A (a+k)).inv ≫ ·) ?_
    rw [σ.hom.naturality_assoc,σ.inv_hom_id_app_assoc]
    rfl

omit [Preadditive K] [Preadditive K'] [S.Additive] [S'.Additive] [F.Additive] in
theorem conjMap_comp {A B C : K} {a b c : ℕ} (x : iterObj S a A ⟶ iterObj S b B)
    (y : iterObj S b B ⟶ iterObj S c C) :
    conjMap F σ (x ≫ y) = conjMap F σ x ≫ conjMap F σ y := by
  unfold conjMap
  rw [F.map_comp]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]

omit [Preadditive K] [Preadditive K'] [S.Additive] [S'.Additive] [F.Additive] in
theorem conjMap_eqToHom {A : K} {m n : ℕ} (h : m = n) :
    conjMap F σ (eqToHom (iterObj_congr S (A := A) h)) = eqToHom (iterObj_congr S' h) := by
  subst h
  unfold conjMap
  rw [eqToHom_refl,eqToHom_refl,F.map_id,Category.id_comp,Iso.inv_hom_id]

omit [Preadditive K] [Preadditive K'] [S.Additive] [S'.Additive] [F.Additive] in
theorem conjMap_id (A : K) (a : ℕ) : conjMap F σ (𝟙 (iterObj S a A)) = 𝟙 _ := by
  unfold conjMap
  rw [F.map_id,Category.id_comp,Iso.inv_hom_id]

omit [Preadditive K] [Preadditive K'] [S.Additive] [S'.Additive] [F.Additive] in
theorem conjMap_compGen {A B C : K} (p q : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (y : iterObj S q.1 B ⟶ iterObj S q.2 C) :
    conjMap F σ (compGen S p q x y) = compGen S' p q (conjMap F σ x) (conjMap F σ y) := by
  unfold compGen
  rw [conjMap_comp,conjMap_comp,conjMap_lift,conjMap_lift]
  exact congrArg (fun f => _ ≫ f ≫ _) (conjMap_eqToHom F σ (Nat.add_comm p.2 q.1))

def ambMap (A B : K) : Amb S A B →+ Amb S' (F.obj A) (F.obj B) :=
  DirectSum.toAddMonoid fun p => (DirectSum.of _ p).comp (conjHom F σ A B p.1 p.2)

omit [S.Additive] [S'.Additive] in
theorem ambMap_of {A B : K} (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B) :
    ambMap F σ A B (DirectSum.of _ p x) = DirectSum.of _ p (conjMap F σ x) :=
  DirectSum.toAddMonoid_of _ _ _

theorem ambMap_comp {A B C : K} (f : Amb S A B) (g : Amb S B C) :
    ambMap F σ A C (ambComp S f g) = ambComp S' (ambMap F σ A B f) (ambMap F σ B C g) := by
  induction f using DirectSum.induction_on with
  | zero => simp only [map_zero,AddMonoidHom.zero_apply]
  | add f f' hf hf' => simp only [map_add,AddMonoidHom.add_apply,hf,hf']
  | of p x =>
    induction g using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add g g' hg hg' => simp only [map_add,hg,hg']
    | of q y =>
      rw [ambComp_of_of,ambMap_of,ambMap_of,ambMap_of,ambComp_of_of,conjMap_compGen]

omit [S.Additive] [S'.Additive] in
theorem ambMap_degree {A B : K} {n m : ℤ} {f : Amb S A B} (hf : f ∈ degSubgroup S A B n m) :
    ambMap F σ A B f ∈ degSubgroup S' (F.obj A) (F.obj B) n m := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨p,x,h,rfl⟩ := hf
    rw [ambMap_of]
    exact of_mem_degSubgroup S' p _ h
  | zero => rw [map_zero]; exact zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | neg f _ hf => rw [map_neg]; exact neg_mem hf

omit [S.Additive] [S'.Additive] in
theorem ambMap_step {A B : K} {f : Amb S A B} (hf : f ∈ stepSubgroup S A B) :
    ambMap F σ A B f ∈ stepSubgroup S' (F.obj A) (F.obj B) := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨p,x,rfl⟩ := hf
    rw [map_sub,ambMap_of,ambMap_of,conjMap_lift]
    exact AddSubgroup.subset_closure ⟨p,conjMap F σ x,rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | neg f _ hf => rw [map_neg]; exact neg_mem hf

def preMap : PreStab S ⥤ PreStab S' where
  obj X := ⟨F.obj X.obj,X.deg⟩
  map {X Y} f := ⟨ambMap F σ X.obj Y.obj f.1,ambMap_degree F σ f.2⟩
  map_id X := PreStab.hom_ext (by
    change ambMap F σ X.obj X.obj (ambId S X.obj) = ambId S' (F.obj X.obj)
    rw [ambId,ambMap_of,conjMap_id]
    rfl)
  map_comp f g := PreStab.hom_ext (ambMap_comp F σ f.1 g.1)

def map : Stab S ⥤ Stab S' :=
  CategoryTheory.Quotient.lift (rel S) (preMap F σ ⋙ toStab S') fun X Y f g h =>
    CategoryTheory.Quotient.sound (rel S') (by
      change ambMap F σ X.obj Y.obj f.1 - ambMap F σ X.obj Y.obj g.1 ∈
        stepSubgroup S' (F.obj X.obj) (F.obj Y.obj)
      rw [← map_sub]
      exact ambMap_step F σ h)

instance map_additive : (map F σ).Additive where
  map_add := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩ ⟨g⟩
    change (toStab S').map ((preMap F σ).map (f + g)) =
      (toStab S').map ((preMap F σ).map f) + (toStab S').map ((preMap F σ).map g)
    rw [← Functor.map_add]
    refine congrArg (toStab S').map (PreStab.hom_ext ?_)
    exact map_add (ambMap F σ X.obj Y.obj) f.1 g.1

theorem map_homOf {A B : K} {n m : ℤ} (p : ℕ × ℕ) (x : iterObj S p.1 A ⟶ iterObj S p.2 B)
    (h : (p.1 : ℤ) + m = p.2 + n) :
    (map F σ).map (homOf S p x h) = homOf S' p (conjMap F σ x) h :=
  congrArg (toStab S').map (PreStab.hom_ext (ambMap_of F σ p x))

theorem map_incl {A B : K} (n : ℤ) (f : A ⟶ B) :
    (map F σ).map ((incl S n).map f) = (incl S' n).map (F.map f) := by
  change (map F σ).map (homOf (A := A) (B := B) (n := n) (m := n) S (0,0) f (by simp)) =
    homOf (A := F.obj A) (B := F.obj B) (n := n) (m := n) S' (0,0) (F.map f) (by simp)
  refine (map_homOf F σ _ _ _).trans ?_
  refine homOf_congr S' rfl (heq_of_eq ?_) _ _
  change 𝟙 (F.obj A) ≫ F.map f ≫ 𝟙 (F.obj B) = F.map f
  rw [Category.id_comp,Category.comp_id]

theorem map_shift {X Y : Stab S} (f : X ⟶ Y) (c : ℤ) :
    (map F σ).map (f⟦c⟧') = ((map F σ).map f)⟦c⟧' := by
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  obtain ⟨f,rfl⟩ := (toStab S).map_surjective (X := X) (Y := Y) f
  change (toStab S').map ((preMap F σ).map ((shiftPre S c).map f)) =
    (toStab S').map ((shiftPre S' c).map ((preMap F σ).map f))
  refine congrArg (toStab S').map (PreStab.hom_ext ?_)
  exact map_zsmul (ambMap F σ X.obj Y.obj) _ f.1

theorem map_eqToHom {X Y : Stab S} (h : X = Y) :
    (map F σ).map (eqToHom h) = eqToHom (congrArg (map F σ).obj h) := by
  rw [eqToHom_map]

theorem map_susp (A : K) (n m : ℤ) (h : n = m + 1) :
    (map F σ).map (suspIso S A n m h).hom =
      (suspIso S' (F.obj A) n m h).hom ≫ (incl S' m).map (σ.inv.app A) := by
  rw [suspIso_hom,suspIso_hom]
  refine (map_homOf F σ (1,0) _ _).trans ?_
  change _ = homOf (A := F.obj A) (B := S'.obj (F.obj A)) (n := n) (m := m) S' (1,0)
      (𝟙 (S'.obj (F.obj A))) (by simp [h,add_comm]) ≫
    homOf (A := S'.obj (F.obj A)) (B := F.obj (S.obj A)) (n := m) (m := m) S' (0,0)
      (σ.inv.app A) (by simp)
  rw [homOf₁_comp_homOf₀]
  refine homOf_congr S' rfl (heq_of_eq ?_) _ _
  change (S'.map (𝟙 (F.obj A)) ≫ σ.inv.app A) ≫ F.map (𝟙 (S.obj A)) ≫ 𝟙 _ =
    𝟙 (S'.obj (F.obj A)) ≫ σ.inv.app A
  simp only [S'.map_id,F.map_id,Category.id_comp,Category.comp_id]
  exact Category.comp_id _

end Bost.MeyerNest.Stable
