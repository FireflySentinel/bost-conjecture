module

public import Bost.MeyerNest.Stable
public import Bost.MeyerNest.TriangulatedAbstract

@[expose] public section

namespace Bost.MeyerNest.Stable

open CategoryTheory Limits Pretriangulated ZeroObject

universe v u

variable {K : Type u} [Category.{v} K] [Preadditive K] (S : K ⥤ K) [S.Additive]

structure CTri where
  A : K
  B : K
  C : K
  u : S.obj B ⟶ C
  v : C ⟶ A
  w : A ⟶ B

variable {S}

def CTri.rot (d : CTri S) : CTri S := ⟨d.C, d.A, S.obj d.B, -S.map d.w, d.u, d.v⟩

def CTri.susp (d : CTri S) : CTri S :=
  ⟨S.obj d.A, S.obj d.B, S.obj d.C, -S.map d.u, S.map d.v, S.map d.w⟩

variable (S) in
noncomputable def CTri.zero [HasZeroObject K] (A : K) : CTri S := ⟨0, A, S.obj A, 𝟙 _, 0, 0⟩

variable (S)

def negIso {C : Type*} [Category C] [Preadditive C] (X : C) : X ≅ X where
  hom := -𝟙 X
  inv := -𝟙 X

@[simps]
def basicTri (d : CTri S) (n : ℤ) : Triangle (Stab S) where
  obj₁ := mk S (S.obj d.B) n
  obj₂ := mk S d.C n
  obj₃ := mk S d.A n
  mor₁ := (incl S n).map d.u
  mor₂ := (incl S n).map d.v
  mor₃ := homOf (A := d.A) (B := S.obj d.B) (n := n) (m := n - 1) S (1, 0) (S.map d.w) (by simp)

structure CTri.Iso (d d' : CTri S) where
  α : d.A ≅ d'.A
  β : d.B ≅ d'.B
  γ : d.C ≅ d'.C
  comm_u : d.u ≫ γ.hom = S.map β.hom ≫ d'.u
  comm_v : d.v ≫ α.hom = γ.hom ≫ d'.v
  comm_w : d.w ≫ β.hom = α.hom ≫ d'.w

variable {S} in
def CTri.Iso.refl (d : CTri S) : CTri.Iso S d d :=
  ⟨CategoryTheory.Iso.refl _, CategoryTheory.Iso.refl _, CategoryTheory.Iso.refl _, by simp, by simp,
    by simp⟩

variable {S} in
def CTri.Iso.symm {d d' : CTri S} (e : CTri.Iso S d d') : CTri.Iso S d' d where
  α := e.α.symm
  β := e.β.symm
  γ := e.γ.symm
  comm_u := by
    change d'.u ≫ e.γ.inv = S.map e.β.inv ≫ d.u
    rw [CategoryTheory.Iso.comp_inv_eq, Category.assoc, e.comm_u, ← Category.assoc,
      ← S.map_comp, CategoryTheory.Iso.inv_hom_id, S.map_id, Category.id_comp]
  comm_v := by
    change d'.v ≫ e.α.inv = e.γ.inv ≫ d.v
    rw [CategoryTheory.Iso.eq_inv_comp, ← Category.assoc, ← e.comm_v, Category.assoc,
      CategoryTheory.Iso.hom_inv_id, Category.comp_id]
  comm_w := by
    change d'.w ≫ e.β.inv = e.α.inv ≫ d.w
    rw [CategoryTheory.Iso.eq_inv_comp, ← Category.assoc, ← e.comm_w, Category.assoc,
      CategoryTheory.Iso.hom_inv_id, Category.comp_id]

variable {S} in
def CTri.Iso.trans {d d' d'' : CTri S} (e : CTri.Iso S d d') (e' : CTri.Iso S d' d'') :
    CTri.Iso S d d'' where
  α := e.α ≪≫ e'.α
  β := e.β ≪≫ e'.β
  γ := e.γ ≪≫ e'.γ
  comm_u := by
    simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← Category.assoc, e.comm_u, Category.assoc, e'.comm_u]
  comm_v := by
    simp only [CategoryTheory.Iso.trans_hom, Category.assoc]
    rw [← Category.assoc, e.comm_v, Category.assoc, e'.comm_v]
  comm_w := by
    simp only [CategoryTheory.Iso.trans_hom, Category.assoc]
    rw [← Category.assoc, e.comm_w, Category.assoc, e'.comm_w]

variable {S} in
def CTri.Iso.rot {d d' : CTri S} (e : CTri.Iso S d d') : CTri.Iso S d.rot d'.rot where
  α := e.γ
  β := e.α
  γ := S.mapIso e.β
  comm_u := by
    change (-S.map d.w) ≫ S.map e.β.hom = S.map e.α.hom ≫ (-S.map d'.w)
    rw [Preadditive.neg_comp, Preadditive.comp_neg, ← S.map_comp, ← S.map_comp, e.comm_w]
  comm_v := e.comm_u
  comm_w := e.comm_v

variable {S} in
def CTri.Iso.susp {d d' : CTri S} (e : CTri.Iso S d d') : CTri.Iso S d.susp d'.susp where
  α := S.mapIso e.α
  β := S.mapIso e.β
  γ := S.mapIso e.γ
  comm_u := by
    change (-S.map d.u) ≫ S.map e.γ.hom = S.map (S.map e.β.hom) ≫ (-S.map d'.u)
    rw [Preadditive.neg_comp, Preadditive.comp_neg, ← S.map_comp, ← S.map_comp, e.comm_u]
  comm_v := by
    change S.map d.v ≫ S.map e.α.hom = S.map e.γ.hom ≫ S.map d'.v
    rw [← S.map_comp, ← S.map_comp, e.comm_v]
  comm_w := by
    change S.map d.w ≫ S.map e.β.hom = S.map e.α.hom ≫ S.map d'.w
    rw [← S.map_comp, ← S.map_comp, e.comm_w]

theorem basicTri_iso {d d' : CTri S} (e : CTri.Iso S d d') (n : ℤ) :
    Nonempty (basicTri S d n ≅ basicTri S d' n) := by
  refine ⟨Triangle.isoMk _ _ ((incl S n).mapIso (S.mapIso e.β)) ((incl S n).mapIso e.γ)
    ((incl S n).mapIso e.α) ?_ ?_ ?_⟩
  · change (incl S n).map d.u ≫ (incl S n).map e.γ.hom =
      (incl S n).map (S.map e.β.hom) ≫ (incl S n).map d'.u
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, e.comm_u]
  · change (incl S n).map d.v ≫ (incl S n).map e.α.hom =
      (incl S n).map e.γ.hom ≫ (incl S n).map d'.v
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, e.comm_v]
  · refine (congrArg (fun r => (basicTri S d n).mor₃ ≫ r)
      (shift_incl S n 1 (S.map e.β.hom))).trans ?_
    refine (homOf₁_comp_homOf₀ S _ _ (by simp) (by simp)).trans ?_
    refine Eq.trans ?_ (homOf₀_comp_homOf₁ S _ _ (by simp) (by simp)).symm
    refine homOf_congr S rfl (heq_of_eq ?_) _ _
    change S.map d.w ≫ S.map e.β.hom = S.map e.α.hom ≫ S.map d'.w
    rw [← S.map_comp, ← S.map_comp, e.comm_w]

theorem shiftTriangle_mor₃ {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] (T : Triangle C) (n : ℤ) :
    ((Triangle.shiftFunctor C n).obj T).mor₃ =
      n.negOnePow • ((T.mor₃)⟦n⟧' ≫ (shiftFunctorComm C (1 : ℤ) n).hom.app T.obj₁) := rfl

theorem shift_basicTri (d : CTri S) (n : ℤ) :
    Nonempty ((Triangle.shiftFunctor (Stab S) 1).obj (basicTri S d n) ≅ basicTri S d (n - 1)) := by
  refine ⟨Triangle.isoMk _ _ (Iso.refl _) (negIso _) (Iso.refl _) ?_ ?_ ?_⟩
  · change ((1 : ℤ).negOnePow • ((incl S n).map d.u)⟦(1 : ℤ)⟧') ≫ (-𝟙 ((mk S d.C n)⟦(1 : ℤ)⟧)) =
      𝟙 ((mk S (S.obj d.B) n)⟦(1 : ℤ)⟧) ≫ (incl S (n - 1)).map d.u
    rw [shift_incl]
    erw [Category.id_comp, Preadditive.comp_neg, Category.comp_id]
    rw [Int.negOnePow_one]
    erw [Units.neg_smul, one_smul, neg_neg]
    rfl
  · change ((1 : ℤ).negOnePow • ((incl S n).map d.v)⟦(1 : ℤ)⟧') ≫ 𝟙 ((mk S d.A n)⟦(1 : ℤ)⟧) =
      (-𝟙 ((mk S d.C n)⟦(1 : ℤ)⟧)) ≫ (incl S (n - 1)).map d.v
    rw [shift_incl]
    erw [Category.comp_id, Preadditive.neg_comp, Category.id_comp]
    rw [Int.negOnePow_one]
    erw [Units.neg_smul, one_smul]
    rfl
  · rw [shiftTriangle_mor₃, basicTri_mor₃]
    change ((1 : ℤ).negOnePow • (homOf (A := d.A) (B := S.obj d.B) (n := n) (m := n - 1) S (1, 0)
        (S.map d.w) (by simp))⟦(1 : ℤ)⟧' ≫
        (shiftFunctorComm (Stab S) (1 : ℤ) 1).hom.app (mk S (S.obj d.B) n)) ≫
        (𝟙 ((mk S (S.obj d.B) n)⟦(1 : ℤ)⟧))⟦(1 : ℤ)⟧' =
      𝟙 ((mk S d.A n)⟦(1 : ℤ)⟧) ≫ homOf (A := d.A) (B := S.obj d.B) (n := n - 1) (m := n - 1 - 1) S
        (1, 0) (S.map d.w) (by simp)
    erw [shift_homOf₁, shiftFunctorComm_hom_app, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.comp_id, Category.id_comp]
    rw [Int.negOnePow_one]
    erw [Units.neg_smul, one_smul, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_neg]

theorem invRotate_basicTri (d : CTri S) (n : ℤ) :
    Nonempty ((basicTri S d n).invRotate ≅ basicTri S d.rot n) := by
  refine ⟨Triangle.isoMk _ _ (suspIso S d.A (n - -1) n (by omega) ≪≫ negIso _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_⟩
  · rw [Triangle.invRotate_mor₁, basicTri_mor₃]
    change (-(homOf (A := d.A) (B := S.obj d.B) (n := n) (m := n - 1) S (1, 0) (S.map d.w)
        (by simp))⟦(-1 : ℤ)⟧' ≫ (shiftEquiv (Stab S) (1 : ℤ)).unitIso.inv.app (mk S (S.obj d.B) n)) ≫
        𝟙 (mk S (S.obj d.B) n) =
      ((suspIso S d.A (n - -1) n (by omega)).hom ≫ (-𝟙 (mk S (S.obj d.A) n))) ≫
        (incl S n).map (-S.map d.w)
    erw [shift_homOf₁, unitIso_inv_app, Category.comp_id, Preadditive.zsmul_comp,
      homOf₁_comp_homOf₀, suspIso_hom, incl_map, Preadditive.comp_neg]
    rw [Category.comp_id]
    erw [Preadditive.neg_comp, homOf₁_comp_homOf₀, ← homOf_zsmul, ← homOf_neg, ← homOf_neg]
    refine homOf_congr S rfl (heq_of_eq ?_) _ _
    erw [Category.comp_id, Category.id_comp]
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one]
    erw [neg_smul, one_smul]
    rfl
  · change (incl S n).map d.u ≫ 𝟙 (mk S d.C n) = 𝟙 (mk S (S.obj d.B) n) ≫ (incl S n).map d.u
    erw [Category.comp_id, Category.id_comp]
  · rw [Triangle.invRotate_mor₃, basicTri_mor₂]
    change ((incl S n).map d.v ≫ (shiftEquiv (Stab S) (1 : ℤ)).counitIso.inv.app (mk S d.A n)) ≫
        ((suspIso S d.A (n - -1) n (by omega)).hom ≫ (-𝟙 (mk S (S.obj d.A) n)))⟦(1 : ℤ)⟧' =
      𝟙 (mk S d.C n) ≫ homOf (A := d.C) (B := S.obj d.A) (n := n) (m := n - 1) S (1, 0)
        (S.map d.v) (by simp)
    have e₂ : (((suspIso S d.A (n - -1) n (by omega)).hom ≫ (-𝟙 (mk S (S.obj d.A) n)) :
        (mk S d.A n)⟦(-1 : ℤ)⟧ ⟶ mk S (S.obj d.A) n))⟦(1 : ℤ)⟧' =
        homOf (A := d.A) (B := S.obj d.A) (n := n - -1 - 1) (m := n - 1) S (1, 0) (𝟙 _)
          (by simp) := by
      change (((suspIso S d.A (n - -1) n (by omega)).hom ≫ (-𝟙 (mk S (S.obj d.A) n)) :
        mk S d.A (n - -1) ⟶ mk S (S.obj d.A) n))⟦(1 : ℤ)⟧' = _
      rw [Preadditive.comp_neg, Category.comp_id, Functor.map_neg, suspIso_hom, shift_homOf₁,
        Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul]
      exact neg_neg _
    refine Eq.trans (congrArg₂ (fun q r => ((incl S n).map d.v ≫ q) ≫ r)
      (counitIso_inv_app S d.A n) e₂) ?_
    change (homOf (A := d.C) (B := d.A) (n := n) (m := n) S (0, 0) d.v (by simp) ≫
        homOf (A := d.A) (B := d.A) (n := n) (m := n - -1 - 1) S (0, 0) (𝟙 d.A) (by simp)) ≫
        homOf (A := d.A) (B := S.obj d.A) (n := n - -1 - 1) (m := n - 1) S (1, 0) (𝟙 (S.obj d.A))
          (by simp) =
      𝟙 (mk S d.C n) ≫ homOf (A := d.C) (B := S.obj d.A) (n := n) (m := n - 1) S (1, 0)
        (S.map d.v) (by simp)
    rw [homOf₀_comp_homOf₀, Category.id_comp]
    refine (homOf₀_comp_homOf₁ S (d.v ≫ 𝟙 d.A) (𝟙 (S.obj d.A)) _ _).trans ?_
    refine homOf_congr S rfl (heq_of_eq ?_) _ _
    simp only [Category.comp_id]
    exact Category.comp_id _

def susp_basicTriIso (d : CTri S) (n : ℤ) :
    basicTri S d (n + 1) ≅ basicTri S d.susp n := by
  refine Triangle.isoMk _ _ (suspIso S (S.obj d.B) (n + 1) n rfl ≪≫ negIso _)
    (suspIso S d.C (n + 1) n rfl) (suspIso S d.A (n + 1) n rfl) ?_ ?_ ?_
  · change homOf (A := S.obj d.B) (B := d.C) (n := n + 1) (m := n + 1) S (0, 0) d.u (by simp) ≫
        homOf (A := d.C) (B := S.obj d.C) (n := n + 1) (m := n) S (1, 0) (𝟙 (S.obj d.C)) (by simp [add_comm]) =
      (homOf (A := S.obj d.B) (B := S.obj (S.obj d.B)) (n := n + 1) (m := n) S (1, 0)
        (𝟙 (S.obj (S.obj d.B))) (by simp [add_comm]) ≫ (-𝟙 (mk S (S.obj (S.obj d.B)) n))) ≫
        homOf (A := S.obj (S.obj d.B)) (B := S.obj d.C) (n := n) (m := n) S (0, 0) (-S.map d.u)
          (by simp [add_comm])
    rw [homOf₀_comp_homOf₁, Preadditive.comp_neg, Category.comp_id, Preadditive.neg_comp,
      homOf₁_comp_homOf₀, ← homOf_neg]
    refine homOf_congr S rfl (heq_of_eq ?_) _ _
    erw [Category.comp_id]
    exact (by simp : S.map d.u = -𝟙 (S.obj (S.obj d.B)) ≫ (-S.map d.u))
  · change homOf (A := d.C) (B := d.A) (n := n + 1) (m := n + 1) S (0, 0) d.v (by simp) ≫
        homOf (A := d.A) (B := S.obj d.A) (n := n + 1) (m := n) S (1, 0) (𝟙 (S.obj d.A)) (by simp [add_comm]) =
      homOf (A := d.C) (B := S.obj d.C) (n := n + 1) (m := n) S (1, 0) (𝟙 (S.obj d.C)) (by simp [add_comm]) ≫
        homOf (A := S.obj d.C) (B := S.obj d.A) (n := n) (m := n) S (0, 0) (S.map d.v) (by simp [add_comm])
    rw [homOf₀_comp_homOf₁, homOf₁_comp_homOf₀]
    refine homOf_congr S rfl (heq_of_eq ?_) _ _
    erw [Category.comp_id, Category.id_comp]
    rfl
  · change homOf (A := d.A) (B := S.obj d.B) (n := n + 1) (m := n + 1 - 1) S (1, 0) (S.map d.w)
        (by simp [add_comm]) ≫ (homOf (A := S.obj d.B) (B := S.obj (S.obj d.B)) (n := n + 1) (m := n) S (1, 0)
        (𝟙 (S.obj (S.obj d.B))) (by simp [add_comm]) ≫ (-𝟙 (mk S (S.obj (S.obj d.B)) n)))⟦(1 : ℤ)⟧' =
      homOf (A := d.A) (B := S.obj d.A) (n := n + 1) (m := n) S (1, 0) (𝟙 (S.obj d.A)) (by simp [add_comm]) ≫
        homOf (A := S.obj d.A) (B := S.obj (S.obj d.B)) (n := n) (m := n - 1) S (1, 0)
          (S.map (S.map d.w)) (by simp [add_comm])
    have e₃ : ((homOf (A := S.obj d.B) (B := S.obj (S.obj d.B)) (n := n + 1) (m := n) S (1, 0)
        (𝟙 (S.obj (S.obj d.B))) (by simp [add_comm]) ≫ (-𝟙 (mk S (S.obj (S.obj d.B)) n)) :
        mk S (S.obj d.B) (n + 1) ⟶ mk S (S.obj (S.obj d.B)) n))⟦(1 : ℤ)⟧' =
        homOf (A := S.obj d.B) (B := S.obj (S.obj d.B)) (n := n + 1 - 1) (m := n - 1) S (1, 0)
          (𝟙 (S.obj (S.obj d.B))) (by simp [add_comm]) := by
      rw [Preadditive.comp_neg, Category.comp_id, Functor.map_neg, shift_homOf₁,
        Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul]
      exact neg_neg _
    refine Eq.trans (congrArg (fun r => homOf (A := d.A) (B := S.obj d.B) (n := n + 1)
      (m := n + 1 - 1) S (1, 0) (S.map d.w) (by simp [add_comm]) ≫ r) e₃) ?_
    refine (homOf₁_comp_homOf₁ S _ _ _ _).trans
      ((homOf_congr S rfl (heq_of_eq ?_) _ _).trans (homOf₁_comp_homOf₁ S _ _ _ _).symm)
    show S.map (S.map d.w) ≫ 𝟙 (S.obj (S.obj d.B)) = S.map (𝟙 (S.obj d.A)) ≫ S.map (S.map d.w)
    simp

theorem susp_basicTri (d : CTri S) (n : ℤ) :
    Nonempty (basicTri S d (n + 1) ≅ basicTri S d.susp n) := ⟨susp_basicTriIso S d n⟩

def CompletionAt {T₁ T₂ : Triangle (Stab S)} (a : T₁.obj₁ ⟶ T₂.obj₁)
    (c : T₁.obj₃ ⟶ T₂.obj₃) : Prop :=
  ∃ b : T₁.obj₂ ⟶ T₂.obj₂, T₁.mor₁ ≫ b = a ≫ T₂.mor₁ ∧ T₁.mor₂ ≫ c = b ≫ T₂.mor₂

theorem completionAt_transport {T₁ T₂ U₁ U₂ : Triangle (Stab S)}
    (e₁ : T₁ ≅ U₁) (e₂ : T₂ ≅ U₂)
    {a : T₁.obj₁ ⟶ T₂.obj₁} {c : T₁.obj₃ ⟶ T₂.obj₃}
    {a' : U₁.obj₁ ⟶ U₂.obj₁} {c' : U₁.obj₃ ⟶ U₂.obj₃}
    (ea : a ≫ e₂.hom.hom₁ = e₁.hom.hom₁ ≫ a')
    (ec : c ≫ e₂.hom.hom₃ = e₁.hom.hom₃ ≫ c')
    (h : CompletionAt S a' c') : CompletionAt S a c := by
  have ea' : a' = e₁.inv.hom₁ ≫ a ≫ e₂.hom.hom₁ := by
    rw [ea, Iso.inv_hom_id_triangle_hom₁_assoc]
  have ec' : c' = e₁.inv.hom₃ ≫ c ≫ e₂.hom.hom₃ := by
    rw [ec, Iso.inv_hom_id_triangle_hom₃_assoc]
  subst a' c'
  obtain ⟨b,hb₁,hb₂⟩ := h
  refine ⟨e₁.hom.hom₂ ≫ b ≫ e₂.inv.hom₂, ?_, ?_⟩
  · have w₁ := e₁.hom.comm₁
    have w₂ := e₂.inv.comm₁
    rw [reassoc_of% w₁, reassoc_of% hb₁]
    simp only [Iso.hom_inv_id_triangle_hom₁_assoc]
    rw [w₂, Iso.hom_inv_id_triangle_hom₁_assoc]
  · have w₁ := e₁.hom.comm₂
    have w₂ := e₂.inv.comm₂
    calc T₁.mor₂ ≫ c = T₁.mor₂ ≫ e₁.hom.hom₃ ≫ (e₁.inv.hom₃ ≫ c ≫ e₂.hom.hom₃) ≫ e₂.inv.hom₃ := by
          simp
      _ = e₁.hom.hom₂ ≫ (U₁.mor₂ ≫ e₁.inv.hom₃ ≫ c ≫ e₂.hom.hom₃) ≫ e₂.inv.hom₃ := by
          rw [reassoc_of% w₁]; simp only [Category.assoc]
      _ = (e₁.hom.hom₂ ≫ b ≫ e₂.inv.hom₂) ≫ T₂.mor₂ := by
          rw [hb₂]; simp only [Category.assoc]; rw [w₂]

theorem transport_square {T₁ T₂ U₁ U₂ : Triangle (Stab S)}
    (e₁ : T₁ ≅ U₁) (e₂ : T₂ ≅ U₂)
    {a : T₁.obj₁ ⟶ T₂.obj₁} {c : T₁.obj₃ ⟶ T₂.obj₃}
    {a' : U₁.obj₁ ⟶ U₂.obj₁} {c' : U₁.obj₃ ⟶ U₂.obj₃}
    (ea : a ≫ e₂.hom.hom₁ = e₁.hom.hom₁ ≫ a')
    (ec : c ≫ e₂.hom.hom₃ = e₁.hom.hom₃ ≫ c')
    (h : T₁.mor₃ ≫ a⟦1⟧' = c ≫ T₂.mor₃) :
    U₁.mor₃ ≫ a'⟦1⟧' = c' ≫ U₂.mor₃ := by
  apply (cancel_epi e₁.hom.hom₃).mp
  calc
    e₁.hom.hom₃ ≫ U₁.mor₃ ≫ a'⟦1⟧' =
        T₁.mor₃ ≫ (e₁.hom.hom₁ ≫ a')⟦1⟧' := by
      rw [Functor.map_comp, ← Category.assoc, ← e₁.hom.comm₃, Category.assoc]
    _ = c ≫ T₂.mor₃ ≫ e₂.hom.hom₁⟦1⟧' := by
      rw [← ea, Functor.map_comp, ← Category.assoc, h, Category.assoc]
    _ = e₁.hom.hom₃ ≫ c' ≫ U₂.mor₃ := by
      rw [e₂.hom.comm₃, ← Category.assoc, ec, Category.assoc]

theorem susp_step_hom₁ (d₁ d₂ : CTri S) (n : ℤ) (k : ℕ)
    (a : iterObj S (k+1) (S.obj d₁.B) ⟶ iterObj S (k+1) (S.obj d₂.B)) :
    homOf (A := S.obj d₁.B) (B := S.obj d₂.B) (n := n+1) (m := n+1) S (k+1,k+1) a (by simp) ≫
      (susp_basicTriIso S d₂ n).hom.hom₁ =
    (susp_basicTriIso S d₁ n).hom.hom₁ ≫
      homOf (A := S.obj d₁.susp.B) (B := S.obj d₂.susp.B) (n := n) (m := n) S (k,k)
      (eqToHom (iterObj_succ_left S (S.obj d₁.B) k).symm ≫ a ≫
        eqToHom (iterObj_succ_left S (S.obj d₂.B) k)) (by simp) := by
  let f := homOf (A := S.obj d₁.B) (B := S.obj d₂.B) (n := n+1) (m := n+1) S (k+1,k+1) a (by simp)
  let g := homOf (A := S.obj (S.obj d₁.B)) (B := S.obj (S.obj d₂.B)) (n := n) (m := n) S (k,k)
      (eqToHom (iterObj_succ_left S (S.obj d₁.B) k).symm ≫ a ≫
        eqToHom (iterObj_succ_left S (S.obj d₂.B) k)) (by simp)
  let i := (suspIso S (S.obj d₁.B) (n+1) n rfl).hom
  let j := (suspIso S (S.obj d₂.B) (n+1) n rfl).hom
  change f ≫ (j ≫ (-𝟙 _)) = (i ≫ (-𝟙 _)) ≫ g
  have h : f ≫ j = i ≫ g := homOf_susp_step S k a
  simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, h]

theorem susp_step_hom₃ (d₁ d₂ : CTri S) (n : ℤ) (k : ℕ)
    (c : iterObj S (k+1) d₁.A ⟶ iterObj S (k+1) d₂.A) :
    homOf (A := d₁.A) (B := d₂.A) (n := n+1) (m := n+1) S (k+1,k+1) c (by simp) ≫
      (susp_basicTriIso S d₂ n).hom.hom₃ =
    (susp_basicTriIso S d₁ n).hom.hom₃ ≫
      homOf (A := d₁.susp.A) (B := d₂.susp.A) (n := n) (m := n) S (k,k)
      (eqToHom (iterObj_succ_left S d₁.A k).symm ≫ c ≫ eqToHom (iterObj_succ_left S d₂.A k)) (by simp) :=
  homOf_susp_step S k c

theorem susp_incl_hom₁ (d₁ d₂ : CTri S) (n : ℤ) (a : S.obj d₁.B ⟶ S.obj d₂.B) :
    (incl S (n+1)).map a ≫ (susp_basicTriIso S d₂ n).hom.hom₁ =
      (susp_basicTriIso S d₁ n).hom.hom₁ ≫ (incl S n).map (S.map a) := by
  change homOf S (0,0) a (by simp) ≫ _ = _ ≫ homOf S (0,0) (S.map a) (by simp)
  rw [homOf_lift S (0,0) a _ 1]
  have e₁ : eqToHom (iterObj_succ_left S (S.obj d₁.B) 0).symm = 𝟙 (S.obj (S.obj d₁.B)) := rfl
  have e₂ : eqToHom (iterObj_succ_left S (S.obj d₂.B) 0) = 𝟙 (S.obj (S.obj d₂.B)) := rfl
  have h := susp_step_hom₁ S d₁ d₂ n 0 (S.map a)
  change homOf S (1,1) (S.map a) (by simp) ≫ _ =
    _ ≫ homOf (A := S.obj (S.obj d₁.B)) (B := S.obj (S.obj d₂.B)) S (0,0)
      (eqToHom (iterObj_succ_left S (S.obj d₁.B) 0).symm ≫ S.map a ≫
        eqToHom (iterObj_succ_left S (S.obj d₂.B) 0)) (by simp) at h
  erw [e₁,e₂,Category.id_comp,Category.comp_id] at h
  exact h

theorem susp_incl_hom₃ (d₁ d₂ : CTri S) (n : ℤ) (c : d₁.A ⟶ d₂.A) :
    (incl S (n+1)).map c ≫ (susp_basicTriIso S d₂ n).hom.hom₃ =
      (susp_basicTriIso S d₁ n).hom.hom₃ ≫ (incl S n).map (S.map c) := by
  change homOf S (0,0) c (by simp) ≫ _ = _ ≫ homOf S (0,0) (S.map c) (by simp)
  rw [homOf_lift S (0,0) c _ 1]
  have e₁ : eqToHom (iterObj_succ_left S d₁.A 0).symm = 𝟙 (S.obj d₁.A) := rfl
  have e₂ : eqToHom (iterObj_succ_left S d₂.A 0) = 𝟙 (S.obj d₂.A) := rfl
  have h := susp_step_hom₃ S d₁ d₂ n 0 (S.map c)
  change homOf S (1,1) (S.map c) (by simp) ≫ _ =
    _ ≫ homOf (A := S.obj d₁.A) (B := S.obj d₂.A) S (0,0)
      (eqToHom (iterObj_succ_left S d₁.A 0).symm ≫ S.map c ≫
        eqToHom (iterObj_succ_left S d₂.A 0)) (by simp) at h
  erw [e₁,e₂,Category.id_comp,Category.comp_id] at h
  exact h

theorem contractible_basicTri [HasZeroObject K] (A : K) (n : ℤ) :
    Nonempty (contractibleTriangle (mk S A n) ≅ basicTri S (CTri.zero S A) (n - 1)) := by
  refine ⟨Triangle.isoMk _ _ (suspIso S A n (n - 1) (by omega)) (suspIso S A n (n - 1) (by omega))
    ((isZero_zero _).iso (isZero_mk S (isZero_zero K) _)) ?_ ?_ ?_⟩
  · change 𝟙 (mk S A n) ≫ (suspIso S A n (n - 1) (by omega)).hom =
      (suspIso S A n (n - 1) (by omega)).hom ≫ (incl S (n - 1)).map (𝟙 (S.obj A))
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id _).symm
  · exact (isZero_mk S (isZero_zero K) _).eq_of_tgt _ _
  · exact (isZero_zero _).eq_of_src _ _

structure ConeClass [HasZeroObject K] where
  mem : Set (CTri S)
  zero_mem : ∀ A : K, CTri.zero S A ∈ mem
  rot_mem : ∀ d ∈ mem, d.rot ∈ mem
  susp_mem : ∀ d ∈ mem, d.susp ∈ mem
  cocone : ∀ {A B : K} (f : A ⟶ B), ∃ d ∈ mem, Nonempty (Arrow.mk f ≅ Arrow.mk d.w)
  complete : ∀ d₁ ∈ mem, ∀ d₂ ∈ mem, ∀ (α : d₁.A ⟶ d₂.A) (β : d₁.B ⟶ d₂.B),
    d₁.w ≫ β = α ≫ d₂.w → ∃ γ : d₁.C ⟶ d₂.C, d₁.u ≫ γ = S.map β ≫ d₂.u ∧ d₁.v ≫ α = γ ≫ d₂.v

namespace ConeClass

variable {S} [HasZeroObject K] (𝒞 : ConeClass S)

def basic : Set (Triangle (Stab S)) := {T | ∃ d ∈ 𝒞.mem, ∃ n : ℤ, T = basicTri S d n}

theorem invRotate_mem : ∀ T ∈ 𝒞.basic, T.invRotate ∈ basicClosure 𝒞.basic := by
  rintro _ ⟨d, hd, n, rfl⟩
  exact ⟨_, ⟨d.rot, 𝒞.rot_mem d hd, n, rfl⟩, invRotate_basicTri S d n⟩

theorem shift_mem :
    ∀ T ∈ 𝒞.basic, (Triangle.shiftFunctor (Stab S) 1).obj T ∈ basicClosure 𝒞.basic := by
  rintro _ ⟨d, hd, n, rfl⟩
  exact ⟨_, ⟨d, hd, n - 1, rfl⟩, shift_basicTri S d n⟩

theorem contractible_mem (X : Stab S) : contractibleTriangle X ∈ basicClosure 𝒞.basic := by
  obtain ⟨⟨A, n⟩⟩ := X
  exact ⟨_, ⟨CTri.zero S A, 𝒞.zero_mem A, n - 1, rfl⟩, contractible_basicTri S A n⟩

theorem cocone_mem {X Y : Stab S} (f : X ⟶ Y) :
    ∃ T ∈ 𝒞.basic, Nonempty (Arrow.mk f ≅ Arrow.mk T.mor₃) := by
  obtain ⟨⟨A, n⟩⟩ := X
  obtain ⟨⟨B, m⟩⟩ := Y
  obtain ⟨p, x, h, -, rfl⟩ := exists_homOf S (A := A) (B := B) (n := n) (m := m) f 0
  obtain ⟨d, hd, ⟨e⟩⟩ := 𝒞.cocone x
  have hk : n = (n - p.1) + p.1 := by omega
  have hk' : m = (n - p.1) + p.2 := by omega
  refine ⟨basicTri S d (n - p.1), ⟨d, hd, n - p.1, rfl⟩, ⟨?_⟩⟩
  refine Arrow.isoMk' _ _ (iterIso S A p.1 n (n - p.1) hk) (iterIso S B p.2 m (n - p.1) hk') ?_ ≪≫
    (incl S (n - p.1)).mapArrow.mapIso e ≪≫
    Arrow.isoMk' _ _ (Iso.refl _) (suspIso S d.B (n - p.1) (n - p.1 - 1) (by omega)) ?_
  · rw [homOf_split S p x h (n - p.1) hk hk']
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · change 𝟙 (Stable.mk S d.A (n - p.1)) ≫ homOf (A := d.A) (B := S.obj d.B) (n := n - p.1)
        (m := n - p.1 - 1) S (1, 0) (S.map d.w) (by simp) =
      homOf (A := d.A) (B := d.B) (n := n - p.1) (m := n - p.1) S (0, 0) d.w (by simp) ≫
        homOf (A := d.B) (B := S.obj d.B) (n := n - p.1) (m := n - p.1 - 1) S (1, 0)
          (𝟙 (S.obj d.B)) (by simp)
    rw [Category.id_comp, homOf₀_comp_homOf₁]
    refine homOf_congr S rfl (heq_of_eq ?_) _ _
    exact (Category.comp_id _).symm

theorem susp_iter (j : ℕ) : ∀ (d : CTri S), d ∈ 𝒞.mem → ∀ (n m : ℤ), m = n + j →
    ∃ d' ∈ 𝒞.mem, Nonempty (basicTri S d m ≅ basicTri S d' n) := by
  induction j with
  | zero =>
    intro d hd n m hm
    obtain rfl : m = n := by simpa using hm
    exact ⟨d, hd, ⟨Iso.refl _⟩⟩
  | succ j ih =>
    intro d hd n m hm
    obtain ⟨d', hd', ⟨e⟩⟩ := ih d hd (n + 1) m (by push_cast at hm; omega)
    obtain ⟨e'⟩ := susp_basicTri S d' n
    exact ⟨d'.susp, 𝒞.susp_mem d' hd', ⟨e ≪≫ e'⟩⟩

theorem complete_base_after (d₁ : CTri S) (hd₁ : d₁ ∈ 𝒞.mem)
    (d₂ : CTri S) (hd₂ : d₂ ∈ 𝒞.mem) (n : ℤ)
    (β : d₁.B ⟶ d₂.B) (γ : d₁.A ⟶ d₂.A) (k : ℕ)
    (hw : EqualAfter S k (d₁.w ≫ β) (γ ≫ d₂.w)) :
    CompletionAt S (T₁ := basicTri S d₁ n) (T₂ := basicTri S d₂ n)
      ((incl S n).map (S.map β)) ((incl S n).map γ) := by
  induction k generalizing d₁ d₂ n with
  | zero =>
    obtain ⟨δ,h₁,h₂⟩ := 𝒞.complete d₁ hd₁ d₂ hd₂ γ β hw
    refine ⟨(incl S n).map δ, ?_, ?_⟩
    · change (incl S n).map d₁.u ≫ (incl S n).map δ =
        (incl S n).map (S.map β) ≫ (incl S n).map d₂.u
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h₁]
    · change (incl S n).map d₁.v ≫ (incl S n).map γ =
        (incl S n).map δ ≫ (incl S n).map d₂.v
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h₂]
  | succ k ih =>
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1,by omega⟩
    have hw' : EqualAfter S k (d₁.susp.w ≫ S.map β) (S.map γ ≫ d₂.susp.w) := by
      change EqualAfter S k (S.map (d₁.w ≫ β)) (S.map (γ ≫ d₂.w)) at hw
      simpa only [CTri.susp, Functor.map_comp] using hw
    exact completionAt_transport S (susp_basicTriIso S d₁ m) (susp_basicTriIso S d₂ m)
      (susp_incl_hom₁ S d₁ d₂ m (S.map β)) (susp_incl_hom₃ S d₁ d₂ m γ)
      (ih d₁.susp (𝒞.susp_mem d₁ hd₁) d₂.susp (𝒞.susp_mem d₂ hd₂) m
        (S.map β) (S.map γ) hw')

theorem complete_base (d₁ : CTri S) (hd₁ : d₁ ∈ 𝒞.mem) (d₂ : CTri S) (hd₂ : d₂ ∈ 𝒞.mem)
    (n : ℤ) (β : d₁.B ⟶ d₂.B) (γ : d₁.A ⟶ d₂.A)
    (hac : (basicTri S d₁ n).mor₃ ≫ ((incl S n).map (S.map β))⟦1⟧' =
      (incl S n).map γ ≫ (basicTri S d₂ n).mor₃) :
    CompletionAt S (T₁ := basicTri S d₁ n) (T₂ := basicTri S d₂ n)
      ((incl S n).map (S.map β)) ((incl S n).map γ) := by
  have e₁ : homOf (A := d₁.A) (B := S.obj d₂.B) (n := n) (m := n - 1) S (1, 0)
      (S.map d₁.w ≫ S.map β) (by simp) =
      homOf (A := d₁.A) (B := S.obj d₂.B) (n := n) (m := n - 1) S (1, 0)
      (S.map γ ≫ S.map d₂.w) (by simp) := by
    exact (homOf₁_comp_homOf₀ S _ _ (by simp) (by simp)).symm.trans
      ((congrArg (fun r => (basicTri S d₁ n).mor₃ ≫ r) (shift_incl S n 1 (S.map β))).symm.trans
        (hac.trans (homOf₀_comp_homOf₁ S _ _ (by simp) (by simp))))
  have ee : homOf (A := d₁.A) (B := S.obj d₂.B) (n := n) (m := n - 1) S (1, 0)
      (S.map (d₁.w ≫ β)) (by simp) =
      homOf (A := d₁.A) (B := S.obj d₂.B) (n := n) (m := n - 1) S (1, 0)
      (S.map (γ ≫ d₂.w)) (by simp) := by
    erw [S.map_comp, S.map_comp]
    exact e₁
  obtain ⟨k,hk⟩ := homOf_eventually_eq S (A := d₁.A) (B := S.obj d₂.B) 1 0 0 (Or.inr rfl)
    (S.map (d₁.w ≫ β)) (S.map (γ ≫ d₂.w)) (by simp) ee
  have move_hom (f : d₁.A ⟶ d₂.B) :
      liftHom S (A := S.obj d₁.A) (B := S.obj d₂.B) (a := 0) (b := 0) k (S.map f) ≍
        liftHom S (A := d₁.A) (B := S.obj d₂.B) (a := 1) (b := 0) k (S.map f) :=
    liftHom_heq S (A := S.obj d₁.A) (B := S.obj d₂.B) (A' := d₁.A) (B' := S.obj d₂.B)
      (a := 0) (b := 0) (a' := 1) (b' := 0) (x := S.map f) (y := S.map f) rfl rfl HEq.rfl k
  have hh : EqualAfter S (k+1) (d₁.w ≫ β) (γ ≫ d₂.w) := by
    change EqualAfter S k (S.map (d₁.w ≫ β)) (S.map (γ ≫ d₂.w))
    exact equalAfter_of_liftHom S k _ _
      (eq_of_heq ((move_hom _).trans ((heq_of_eq hk).trans (move_hom _).symm)))
  exact 𝒞.complete_base_after d₁ hd₁ d₂ hd₂ n β γ _ hh

theorem complete_staged (d₁ : CTri S) (hd₁ : d₁ ∈ 𝒞.mem) (d₂ : CTri S) (hd₂ : d₂ ∈ 𝒞.mem)
    (n : ℤ) (k : ℕ)
    (a : iterObj S k (S.obj d₁.B) ⟶ iterObj S k (S.obj d₂.B))
    (c : iterObj S k d₁.A ⟶ iterObj S k d₂.A)
    (hac : (basicTri S d₁ n).mor₃ ≫ (homOf (n := n) (m := n) S (k,k) a (by simp))⟦1⟧' =
      homOf (n := n) (m := n) S (k,k) c (by simp) ≫ (basicTri S d₂ n).mor₃) :
    CompletionAt S (T₁ := basicTri S d₁ n) (T₂ := basicTri S d₂ n)
      (homOf S (k,k) a (by simp)) (homOf S (k,k) c (by simp)) := by
  induction k generalizing d₁ d₂ n with
  | zero =>
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1,by omega⟩
    change (basicTri S d₁ (m+1)).mor₃ ≫ ((incl S (m+1)).map a)⟦1⟧' =
      (incl S (m+1)).map c ≫ (basicTri S d₂ (m+1)).mor₃ at hac
    have ea := susp_incl_hom₁ S d₁ d₂ m a
    have ec := susp_incl_hom₃ S d₁ d₂ m c
    exact completionAt_transport S (susp_basicTriIso S d₁ m) (susp_basicTriIso S d₂ m) ea ec
      (𝒞.complete_base d₁.susp (𝒞.susp_mem d₁ hd₁) d₂.susp (𝒞.susp_mem d₂ hd₂)
        m a (S.map c) (transport_square S (susp_basicTriIso S d₁ m) (susp_basicTriIso S d₂ m) ea ec hac))
  | succ k ih =>
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1,by omega⟩
    have ea := susp_step_hom₁ S d₁ d₂ m k a
    have ec := susp_step_hom₃ S d₁ d₂ m k c
    exact completionAt_transport S (susp_basicTriIso S d₁ m) (susp_basicTriIso S d₂ m) ea ec
      (ih d₁.susp (𝒞.susp_mem d₁ hd₁) d₂.susp (𝒞.susp_mem d₂ hd₂)
        m _ _ (transport_square S (susp_basicTriIso S d₁ m) (susp_basicTriIso S d₂ m) ea ec hac))

theorem complete_same (d₁ : CTri S) (hd₁ : d₁ ∈ 𝒞.mem) (d₂ : CTri S) (hd₂ : d₂ ∈ 𝒞.mem)
    (n : ℤ) : Complete₃ (basicTri S d₁ n) (basicTri S d₂ n) := by
  intro a c hac
  obtain ⟨⟨p,q⟩,c',hc,-,rfl⟩ := exists_homOf S c 0
  obtain ⟨⟨k,l⟩,a',ha,hk,rfl⟩ := exists_homOf S a p
  have hpq : p = q := by dsimp at hc; omega
  have hkl : k = l := by dsimp at ha; omega
  subst q l
  obtain ⟨c'',hc'',hcc⟩ := homOf_move S (p,p) (k,k) c' hc hk (by simp [Nat.add_comm])
  rw [hcc] at hac ⊢
  exact 𝒞.complete_staged d₁ hd₁ d₂ hd₂ n k a' c'' hac


theorem complete_mem : ∀ T₁ ∈ 𝒞.basic, ∀ T₂ ∈ 𝒞.basic, Complete₃ T₁ T₂ := by
  rintro _ ⟨d₁, hd₁, n₁, rfl⟩ _ ⟨d₂, hd₂, n₂, rfl⟩
  obtain ⟨d₁', hd₁', ⟨e₁⟩⟩ := 𝒞.susp_iter (n₁ - min n₁ n₂).toNat d₁ hd₁ (min n₁ n₂) n₁ (by omega)
  obtain ⟨d₂', hd₂', ⟨e₂⟩⟩ := 𝒞.susp_iter (n₂ - min n₁ n₂).toNat d₂ hd₂ (min n₁ n₂) n₂ (by omega)
  exact Complete₃.of_iso e₁ e₂ (𝒞.complete_same d₁' hd₁' d₂' hd₂' _)

@[instance_reducible]
def pretriangulated : Pretriangulated (Stab S) :=
  pretriangulatedOfBasic 𝒞.basic 𝒞.invRotate_mem 𝒞.shift_mem 𝒞.contractible_mem 𝒞.cocone_mem
    𝒞.complete_mem

theorem mem_distTriang (d : CTri S) (hd : d ∈ 𝒞.mem) (n : ℤ) :
    basicTri S d n ∈ 𝒞.pretriangulated.distinguishedTriangles :=
  mem_basicClosure _ ⟨d, hd, n, rfl⟩

end ConeClass

section OfGen

variable {S} [HasZeroObject K]

omit [Preadditive K] [S.Additive] [HasZeroObject K] in
theorem complete_transport {d₁ d₂ t₁ t₂ : CTri S} (e₁ : CTri.Iso S d₁ t₁) (e₂ : CTri.Iso S d₂ t₂)
    (H : ∀ (α : t₁.A ⟶ t₂.A) (β : t₁.B ⟶ t₂.B), t₁.w ≫ β = α ≫ t₂.w →
      ∃ γ : t₁.C ⟶ t₂.C, t₁.u ≫ γ = S.map β ≫ t₂.u ∧ t₁.v ≫ α = γ ≫ t₂.v)
    (α : d₁.A ⟶ d₂.A) (β : d₁.B ⟶ d₂.B) (h : d₁.w ≫ β = α ≫ d₂.w) :
    ∃ γ : d₁.C ⟶ d₂.C, d₁.u ≫ γ = S.map β ≫ d₂.u ∧ d₁.v ≫ α = γ ≫ d₂.v := by
  have w₁ : t₁.w ≫ e₁.β.inv = e₁.α.inv ≫ d₁.w := e₁.symm.comm_w
  have u₂ : t₂.u ≫ e₂.γ.inv = S.map e₂.β.inv ≫ d₂.u := e₂.symm.comm_u
  have v₂ : t₂.v ≫ e₂.α.inv = e₂.γ.inv ≫ d₂.v := e₂.symm.comm_v
  obtain ⟨γ', hu, hv⟩ := H (e₁.α.inv ≫ α ≫ e₂.α.hom) (e₁.β.inv ≫ β ≫ e₂.β.hom) (by
    rw [← Category.assoc, w₁, Category.assoc, reassoc_of% h, e₂.comm_w]
    simp only [Category.assoc])
  refine ⟨e₁.γ.hom ≫ γ' ≫ e₂.γ.inv, ?_, ?_⟩
  · rw [reassoc_of% e₁.comm_u, reassoc_of% hu, u₂, ← Category.assoc, ← Category.assoc,
      ← S.map_comp, ← S.map_comp]
    simp
  · rw [Category.assoc, Category.assoc, ← v₂, ← reassoc_of% hv]
    simp only [CategoryTheory.Iso.hom_inv_id]
    rw [← reassoc_of% e₁.comm_v]
    simp

def ConeClass.ofGen (T : Set (CTri S))
    (zero : ∀ A : K, ∃ d ∈ T, Nonempty (CTri.Iso S (CTri.zero S A) d))
    (rot : ∀ d ∈ T, ∃ d' ∈ T, Nonempty (CTri.Iso S d.rot d'))
    (susp : ∀ d ∈ T, ∃ d' ∈ T, Nonempty (CTri.Iso S d.susp d'))
    (cocone : ∀ {A B : K} (f : A ⟶ B), ∃ d ∈ T, Nonempty (Arrow.mk f ≅ Arrow.mk d.w))
    (complete : ∀ d₁ ∈ T, ∀ d₂ ∈ T, ∀ (α : d₁.A ⟶ d₂.A) (β : d₁.B ⟶ d₂.B),
      d₁.w ≫ β = α ≫ d₂.w → ∃ γ : d₁.C ⟶ d₂.C, d₁.u ≫ γ = S.map β ≫ d₂.u ∧ d₁.v ≫ α = γ ≫ d₂.v) :
    ConeClass S where
  mem := {d | ∃ t ∈ T, Nonempty (CTri.Iso S d t)}
  zero_mem A := zero A
  rot_mem := by
    rintro d ⟨t, ht, ⟨e⟩⟩
    obtain ⟨t', ht', ⟨e'⟩⟩ := rot t ht
    exact ⟨t', ht', ⟨e.rot.trans e'⟩⟩
  susp_mem := by
    rintro d ⟨t, ht, ⟨e⟩⟩
    obtain ⟨t', ht', ⟨e'⟩⟩ := susp t ht
    exact ⟨t', ht', ⟨e.susp.trans e'⟩⟩
  cocone f := by
    obtain ⟨d, hd, e⟩ := cocone f
    exact ⟨d, ⟨d, hd, ⟨CTri.Iso.refl d⟩⟩, e⟩
  complete := by
    rintro d₁ ⟨t₁, ht₁, ⟨e₁⟩⟩ d₂ ⟨t₂, ht₂, ⟨e₂⟩⟩ α β h
    exact complete_transport e₁ e₂ (complete t₁ ht₁ t₂ ht₂) α β h

end OfGen

end Bost.MeyerNest.Stable
