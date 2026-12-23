module

public import Bost.Criterion.Haar.RealificationSeparable
public import Bost.Criterion.ComplexificationPlane
public import Bost.KK.Bott11.BottNatural
public import Bost.KK.Bott11.Periodicity
public import Bost.KK.SuspensionIteration
public import Bost.KK.Realify.Adjunction

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Haar

open KK KK.Complexify KK.Existence KK.Bott11 KK.CliffordTower Statement Analytic MeyerNest

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]

theorem planeHom_evalHom {X Y : Obj.{u} ℝ G} [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] (f : EquivHom X Y) :
    (planeHom f).comp (evalHom Y) = (evalHom X).comp f.susp :=
  EquivHom.ext fun g => ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t => by
    change (form Y).re (complexValueHom f (val X (show sub X from g) (line t, 0))) =
      f.toHom (evalFun X g t)
    rw [← evalFun_ι]
    change (form Y).re ((complexHom f).toHom ((form X).ι (evalFun X g t))) = _
    rw [complexHom_ι, (form Y).re_ι]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem chi_natural_hom {X Y : Obj.{u} ℝ G} (f : EquivHom X Y) :
    ofHom f ≫ chi Y = chi X ≫ ofHom f.susp := by
  have h : ofHom (planeHom f) ≫ ofHom (evalHom Y) = ofHom (evalHom X) ≫ ofHom f.susp := by
    rw [← ofHom_comp, ← ofHom_comp, planeHom_evalHom]
  change ofHom f ≫ bottClass Y ≫ ofHom (evalHom Y) =
    (bottClass X ≫ ofHom (evalHom X)) ≫ ofHom f.susp
  rw [← KK.comp_assoc', bottClass_natural, KK.comp_assoc', h]
  exact (KK.comp_assoc' _ _ _).symm

theorem chi_natural {X Y : Obj.{u} ℝ G} (x : X ⟶ Y) : x ≫ chi Y = chi X ≫ KK.suspClasses x :=
  KK_natural_ofHom (U := 𝟭 _) (V := KK.suspension) (fun Z => chi Z)
    (fun f => (chi_natural_hom f).trans
      (congrArg (chi _ ≫ ·) (KK.suspClasses_ofHom f).symm)) x

theorem comp_zsmul_zero {C : Type*} [Category C] [Preadditive C] {W X Y Z : C} (f : W ⟶ X)
    (g : X ⟶ Y) (k : Y ⟶ Z) (a b : ℤ) (g' : X ⟶ Y) (hg : g' = b • g) (h : (f ≫ g) ≫ k = 0) :
    ((a • f) ≫ g') ≫ k = 0 := by
  rw [hg, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Preadditive.zsmul_comp, h, smul_zero, smul_zero]

theorem chi_iterate (A : Obj.{u} ℝ G) :
    (chi A ≫ KK.suspClasses (chi A)) ≫ KK.suspClasses (KK.suspClasses (chi A)) = 0 := by
  have h₁ : chi A ≫ KK.suspClasses (chi A) = chi A ≫ chi A.susp := (chi_natural (chi A)).symm
  have h₂ : chi A.susp ≫ KK.suspClasses (chi A.susp) = chi A.susp ≫ chi A.susp.susp :=
    (chi_natural (chi A.susp)).symm
  have h₃ : KK.suspClasses (chi A) ≫ KK.suspClasses (KK.suspClasses (chi A)) =
      KK.suspClasses (chi A) ≫ KK.suspClasses (chi A.susp) := by
    rw [← KK.suspClasses_comp, h₁, KK.suspClasses_comp]
  refine (KK.comp_assoc' _ _ _).trans ?_
  refine (congrArg (chi A ≫ ·) h₃).trans ?_
  refine (KK.comp_assoc' _ _ _).symm.trans ?_
  refine (congrArg (· ≫ KK.suspClasses (chi A.susp)) h₁).trans ?_
  refine (KK.comp_assoc' _ _ _).trans ?_
  refine (congrArg (chi A ≫ ·) h₂).trans ?_
  exact (KK.comp_assoc' _ _ _).symm.trans (chi_cube A)

set_option hygiene false in
local notation "S" => (KK.suspension : Obj.{u} ℝ G ⥤ Obj.{u} ℝ G)

local instance : Pretriangulated (Stable.Stab S) :=
  (KKCone.coneClass (𝕜 := ℝ) (G := G)).pretriangulated

theorem schickTriangle_of (hβ : ∀ A : Obj.{u} ℝ G, IsIso (bottClass A)) :
    SchickTriangle.{u} G := by
  intro A
  let := hβ A
  let c := complexificationHom A
  let d : Stable.CTri S := KKCone.tri c
  let e : A ≅ (Criterion.coneObj A).susp := asIso (bottClass A) ≪≫ planeConeIso A
  let e₁ : Stable.mk S (Criterion.coneObj A) 0 ≅ Stable.mk S A (-1) :=
    Stable.suspIso S (Criterion.coneObj A) 0 (-1) rfl ≪≫ (Stable.incl S (-1)).mapIso e.symm
  let e₃ : Stable.mk S d.B 0 ≅ Stable.mk S ((S).obj d.B) (-1) := Stable.suspIso S d.B 0 (-1) rfl
  let φ : Stable.mk S A (-1) ⟶ Stable.mk S A 0 := e₁.inv ≫ (Stable.incl S 0).map d.v
  let ψ : Stable.mk S d.B 0 ⟶ (Stable.mk S A (-1))⟦(1 : ℤ)⟧ :=
    e₃.hom ≫ (-(((Stable.incl S 0).map d.u)⟦(1 : ℤ)⟧')) ≫ e₁.hom⟦(1 : ℤ)⟧'
  have hT := (KKCone.coneClass (𝕜 := ℝ) (G := G)).mem_distTriang d
    (complexification_triangle A) 0
  have hR := rot_of_distTriang _ hT
  have hw : (Stable.incl S 0).map d.w ≫ e₃.hom = (Stable.basicTri S d 0).mor₃ := by
    refine (Stable.homOf_comp S (0, 0) (1, 0) d.w (𝟙 ((S).obj d.B)) (by simp) (by simp)).trans ?_
    refine Stable.homOf_congr S rfl (heq_of_eq ?_) _ (by simp)
    change (S).map d.w ≫ 𝟙 _ ≫ 𝟙 _ = (S).map d.w
    rw [Category.comp_id, Category.comp_id]
  have hφ : φ = Stable.homOf (A := A) (B := A) (n := -1) (m := 0) S (0, 1) (chi A)
      (by simp) := by
    have h₁ : (Stable.incl S (-1)).map e.hom ≫
        (Stable.suspIso S (Criterion.coneObj A) 0 (-1) rfl).inv =
        Stable.homOf (A := A) (B := Criterion.coneObj A) (n := -1) (m := 0) S (0, 1) e.hom
          (by simp) := by
      refine (Stable.homOf_comp S (0, 0) (0, 1) e.hom (𝟙 ((Criterion.coneObj A).susp))
        (by simp) (by simp)).trans ?_
      refine Stable.homOf_congr S rfl (heq_of_eq ?_) _ _
      change e.hom ≫ 𝟙 _ ≫ 𝟙 _ = e.hom
      rw [Category.comp_id, Category.comp_id]
    have h₂ : Stable.homOf (A := A) (B := Criterion.coneObj A) (n := -1) (m := 0) S (0, 1) e.hom
          (by simp) ≫ (Stable.incl S 0).map d.v =
        Stable.homOf (A := A) (B := A) (n := -1) (m := 0) S (0, 1) (chi A) (by simp) := by
      refine (Stable.homOf_comp S (0, 1) (0, 0) e.hom d.v (by simp) (by simp)).trans ?_
      refine Stable.homOf_congr S rfl (heq_of_eq ?_) _ _
      change e.hom ≫ 𝟙 _ ≫ (S).map d.v = chi A
      exact (congrArg (e.hom ≫ ·) (Category.id_comp _)).trans (chi_eq_cone A).symm
    change ((Stable.incl S (-1)).map e.hom ≫
      (Stable.suspIso S (Criterion.coneObj A) 0 (-1) rfl).inv) ≫ (Stable.incl S 0).map d.v = _
    exact (congrArg (· ≫ (Stable.incl S 0).map d.v) h₁).trans h₂
  refine ⟨φ, ψ, ?_, ?_⟩
  · have hu : (Stable.incl S 0).map (ofHom (Realify.unit A)) = (Stable.incl S 0).map d.w := rfl
    rw [hu]
    refine isomorphic_distinguished _ hR _
      (Triangle.isoMk _ _ e₁.symm (Iso.refl _) e₃ ?_ ?_ ?_)
    · exact Category.comp_id _
    · exact hw.trans (Category.id_comp _).symm
    · change (e₃.hom ≫ (-(((Stable.incl S 0).map d.u)⟦(1 : ℤ)⟧')) ≫ e₁.hom⟦(1 : ℤ)⟧') ≫
          e₁.inv⟦(1 : ℤ)⟧' = e₃.hom ≫ (-(((Stable.incl S 0).map d.u)⟦(1 : ℤ)⟧'))
      refine (Category.assoc _ _ _).trans (congrArg (e₃.hom ≫ ·) ?_)
      refine (Category.assoc _ _ _).trans ?_
      have h : e₁.hom⟦(1 : ℤ)⟧' ≫ e₁.inv⟦(1 : ℤ)⟧' = 𝟙 _ :=
        ((shiftFunctor (Stable.Stab S) (1 : ℤ)).mapIso e₁).hom_inv_id
      refine (congrArg ((-(((Stable.incl S 0).map d.u)⟦(1 : ℤ)⟧')) ≫ ·) h).trans ?_
      erw [Category.comp_id]
  · have h := chi_iterate A
    have key (a b : ℤ) (n m : ℤ) (h₁ : ((0 : ℕ) : ℤ) + m = ((1 : ℕ) : ℤ) + n)
        (k l : ℤ) (h₂ : ((0 : ℕ) : ℤ) + k = ((1 : ℕ) : ℤ) + m)
        (h₃ : ((0 : ℕ) : ℤ) + l = ((1 : ℕ) : ℤ) + k) :
        Stable.homOf (A := A) (B := A) (n := n) (m := m) S (0, 1) (a • chi A) h₁ ≫
          Stable.homOf (A := A) (B := A) (n := m) (m := k) S (0, 1) (b • chi A) h₂ ≫
          Stable.homOf (A := A) (B := A) (n := k) (m := l) S (0, 1) (chi A) h₃ = 0 := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ Stable.homOf (A := A) (B := A) (n := k) (m := l) S (0, 1) (chi A) h₃)
        (Stable.homOf_comp S (0, 1) (0, 1) (a • chi A) (b • chi A) h₁ h₂)).trans ?_
      refine (Stable.homOf_comp S _ (0, 1) _ (chi A) _ h₃).trans ?_
      refine Eq.trans ?_ (Stable.homOf_zero (A := A) (B := A) (n := n) (m := l) S (0, 3)
        (by push_cast at h₁ h₂ h₃ ⊢; omega))
      refine Stable.homOf_congr S rfl (heq_of_eq ?_) _ _
      change ((a • chi A) ≫ 𝟙 _ ≫ (S).map (b • chi A)) ≫ 𝟙 _ ≫ (S).map ((S).map (chi A)) = 0
      erw [Category.id_comp, Category.id_comp]
      exact comp_zsmul_zero _ _ _ a b _ ((S).map_zsmul) h
    have hs : ∃ a : ℤ, φ⟦(1 : ℤ)⟧' =
        Stable.homOf (A := A) (B := A) (n := -1 - 1) (m := 0 - 1) S (0, 1) (a • chi A)
          (by simp) := by
      rw [hφ]
      exact ⟨_, Stable.shift_homOf S (0, 1) (chi A) _ 1⟩
    obtain ⟨a, ha⟩ := hs
    have hs' : ∃ b : ℤ, (φ⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' =
        Stable.homOf (A := A) (B := A) (n := -1 - 1 - 1) (m := 0 - 1 - 1) S (0, 1) (b • chi A)
          (by simp) := by
      rw [ha]
      refine ⟨_, (Stable.shift_homOf S (0, 1) (a • chi A) _ 1).trans
        (Stable.homOf_congr S rfl (heq_of_eq (smul_smul _ _ _)) _ _)⟩
    obtain ⟨b, hb⟩ := hs'
    exact (congrArg₂ (· ≫ ·) hb (congrArg₂ (· ≫ ·) ha hφ)).trans (key b a _ _ _ _ _ _ _)

theorem schickTriangle : SchickTriangle.{u} G :=
  schickTriangle_of fun A => (bottIso A).isIso_hom

end Bost.Criterion.Haar
