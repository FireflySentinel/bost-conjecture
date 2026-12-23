module

public import Bost.CoefficientAssembly.TransportNerve

@[expose] public section

noncomputable section
open scoped Classical
open CategoryTheory CategoryTheory.Idempotents

namespace Bost.CrossedProduct.NerveCoordinates

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}
  {X : Type*} [MulAction G X] {J : Type} {n : J → ℕ}
  (p : NerveCoordinates X n α) (v : TransportIdempotents α X)

structure Cone where
  toVertex : ∀ j, p.vertex j ⟶ v
  coherent : ∀ i j, p.transition i j ≫ toVertex i = toVertex j

@[ext] theorem Cone.ext {F H : p.Cone v} (h : ∀ i, F.toVertex i = H.toVertex i) : F = H := by
  cases F with
  | mk a ha =>
    cases H with
    | mk c hc =>
      obtain rfl := funext h
      rfl

def extendedSizes (n : J → ℕ) (m : ℕ) : Option J → ℕ
  | none => m
  | some j => n j

def extendedVertex : Option J → TransportIdempotents α X
  | none => v
  | some j => p.vertex j

variable {p v} (F : p.Cone v) (a : J)

def Cone.connective : ∀ j, p.vertex a ⟶ extendedVertex p v j
  | none => F.toVertex a
  | some j => p.transition j a

def Cone.extendedArrow (i j : Option J) : extendedVertex p v j ⟶ extendedVertex p v i :=
  Groupoid.inv (F.connective a j) ≫ F.connective a i

theorem Cone.extendedArrow_comp (i j k : Option J) :
    F.extendedArrow a j k ≫ F.extendedArrow a i j = F.extendedArrow a i k := by
  simp [Cone.extendedArrow, Category.assoc]

private theorem Cone.extendedArrow_old (i j : J) :
    F.extendedArrow a (some i) (some j) = p.transition i j := by
  change Groupoid.inv (p.transition j a) ≫ p.transition i a = _
  rw [← p.comp_transition i j a, ← Category.assoc]
  simp

private theorem Cone.extendedArrow_to (j : J) : F.extendedArrow a none (some j) = F.toVertex j := by
  change Groupoid.inv (p.transition j a) ≫ F.toVertex a = _
  rw [← F.coherent j a, ← Category.assoc]
  simp

private theorem Cone.extendedArrow_from (i : J) :
    F.extendedArrow a (some i) none = Groupoid.inv (F.toVertex i) := by
  have he := F.extendedArrow_comp a (some i) none (some i)
  rw [F.extendedArrow_to a i, F.extendedArrow_old a, p.id_transition] at he
  let g : v ⟶ p.vertex i := Groupoid.inv (F.toVertex i)
  let k : v ⟶ p.vertex i := F.extendedArrow a (some i) none
  have hf : g ≫ (F.toVertex i ≫ k) = g ≫ 𝟙 (p.vertex i) :=
    congrArg (fun u : p.vertex i ⟶ p.vertex i => g ≫ u) he
  have hCancel : g ≫ F.toVertex i = 𝟙 v := by simp [g]
  rw [← Category.assoc, hCancel, Category.id_comp, Category.comp_id] at hf
  exact hf

private theorem Cone.extendedArrow_new : F.extendedArrow a none none = 𝟙 v := by
  change Groupoid.inv (F.toVertex a) ≫ F.toVertex a = 𝟙 v
  simp

def Cone.append : NerveCoordinates X (extendedSizes n v.of.X.size) α := by
  let sz := extendedSizes n v.of.X.size
  have h (i : Option J) : (extendedVertex p v i).of.X.size = sz i := by cases i <;> rfl
  let arrow (i j : Option J) : Matrix (Fin (sz i)) (Fin (sz j)) (CrossedProduct α) :=
    (F.extendedArrow a i j).iso.hom.f.val.submatrix (Fin.cast (h i).symm) (Fin.cast (h j).symm)
  refine ⟨(fun i => (extendedVertex p v i.1).of.X.position (Fin.cast (h i.1).symm i.2),
    ⟨arrow, ?_⟩), ?_⟩
  · intro i j k
    have he := congrArg (fun u => u.iso.hom.f.val) (F.extendedArrow_comp a i j k)
    change (F.extendedArrow a i j).iso.hom.f.val * (F.extendedArrow a j k).iso.hom.f.val =
      (F.extendedArrow a i k).iso.hom.f.val at he
    exact (Matrix.submatrix_mul_equiv _ _ _ (finCongr (h j).symm) _).trans
      (congrArg (fun m => m.submatrix (Fin.cast (h i).symm) (Fin.cast (h k).symm)) he)
  · rintro ⟨i,x⟩ g ⟨j,y⟩ hm
    exact (F.extendedArrow a i j).iso.hom.f.property _ _ g hm

@[simp] theorem Cone.append_precomp_some : (F.append a).precomp some = p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    funext i j
    change (F.extendedArrow a (some i) (some j)).iso.hom.f.val = _
    rw [F.extendedArrow_old a]
    rfl

theorem Cone.append_independent (b : J) : F.append a = F.append b := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    funext i j
    have he : F.extendedArrow a i j = F.extendedArrow b i j := by
      rcases i with (_ | i) <;> rcases j with (_ | j)
      · rw [F.extendedArrow_new a, F.extendedArrow_new b]
      · rw [F.extendedArrow_to a, F.extendedArrow_to b]
      · rw [F.extendedArrow_from a, F.extendedArrow_from b]
      · rw [F.extendedArrow_old a, F.extendedArrow_old b]
    simp only [Cone.append, he]

def Cone.restrict {K : Type} (g : K → J) : (p.precomp g).Cone v :=
  ⟨fun j => F.toVertex (g j), fun i j => F.coherent (g i) (g j)⟩

theorem extendedSizes_map {K : Type} (g : K → J) (n : J → ℕ) (m : ℕ) :
    extendedSizes n m ∘ Option.map g = extendedSizes (n ∘ g) m := by
  funext i
  cases i <;> rfl

def castSizes {K : Type} {n m : K → ℕ} (h : n = m) (p : NerveCoordinates X n α) :
    NerveCoordinates X m α := h ▸ p

private theorem castSizes_pos {K : Type} {n m : K → ℕ} (h : n = m) (p : NerveCoordinates X n α)
    (i : K) (j : Fin (m i)) :
    (castSizes h p).val.1 ⟨i,j⟩ = p.val.1 ⟨i, Fin.cast (congrFun h i).symm j⟩ := by
  subst m
  rfl

private theorem castSizes_entry {K : Type} {n m : K → ℕ} (h : n = m) (p : NerveCoordinates X n α)
    (i j : K) (a : Fin (m i)) (b : Fin (m j)) :
    (castSizes h p).val.2.val i j a b = p.val.2.val i j (Fin.cast (congrFun h i).symm a)
      (Fin.cast (congrFun h j).symm b) := by
  subst m
  rfl

theorem Cone.append_restrict {K : Type} (g : K → J) (a : K) :
    castSizes (extendedSizes_map g n v.of.X.size) ((F.append (g a)).precomp (Option.map g)) =
      (F.restrict g).append a := by
  apply Subtype.ext
  apply Prod.ext
  · funext ⟨i,j⟩
    rw [castSizes_pos]
    cases i <;> rfl
  · apply Subtype.ext
    funext i j u w
    rw [castSizes_entry]
    cases i <;> cases j <;> rfl

def constant {K : Type} (v : TransportIdempotents α X) :
    NerveCoordinates X (fun _ : K => v.of.X.size) α :=
  ⟨(fun i => v.of.X.position i.2, ⟨fun _ _ => v.of.p.val, fun _ _ _ => congrArg Subtype.val v.of.idem⟩),
    fun i g j h => v.of.p.property i.2 j.2 g h⟩

@[simp] theorem Cone.append_precomp_none {K : Type} :
    (F.append a).precomp (fun _ : K => none) = constant v := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    funext i j
    change (F.extendedArrow a none none).iso.hom.f.val = _
    rw [F.extendedArrow_new a]
    rfl

open Bost.CoefficientAssembly in
abbrev objectOfPositioned [TopologicalSpace X] {m : ℕ} (V : CrossedPositioned α X (Fin m)) :
    TransportIdempotents α X :=
  ⟨⟨⟨m,V.val.1⟩, ⟨V.val.2.val, (mem_crossedEndomorphisms _ _).1 V.property⟩,
    Subtype.ext V.val.2.property⟩⟩

open Bost.CoefficientAssembly in
set_option backward.isDefEq.respectTransparency false in
theorem continuous_append {Y : Type*} [TopologicalSpace Y] [TopologicalSpace X] {m : ℕ}
    (P : ContinuousMap Y (NerveCoordinates X n α))
    (V : ContinuousMap Y (CrossedPositioned α X (Fin m)))
    (F : ∀ y, (P y).Cone (objectOfPositioned (V y)))
    (h : ∀ j, Continuous (fun y => by exact ((F y).toVertex j).iso.hom.f.val :
      Y → Matrix (Fin m) (Fin (n j)) (CrossedProduct α)))
    (h' : ∀ j, Continuous (fun y => by exact ((F y).toVertex j).iso.inv.f.val :
      Y → Matrix (Fin (n j)) (Fin m) (CrossedProduct α))) (a : J) :
    Continuous (fun y => by exact (F y).append a : Y → NerveCoordinates X (extendedSizes n m) α) := by
  let W : Y → NerveCoordinates X (extendedSizes n m) α := fun y => by exact (F y).append a
  have hpos : Continuous fun y => (W y).val.1 := by
    refine continuous_pi ?_
    rintro ⟨i, k⟩
    cases i with
    | none => exact (continuous_apply k).comp V.continuous.subtype_val.fst
    | some i => exact (continuous_apply (⟨i,k⟩ : Σ j, Fin (n j))).comp P.continuous.subtype_val.fst
  have hm : Continuous fun y => (W y).val.2.val := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    rcases i with (_ | i) <;> rcases j with (_ | j)
    · change Continuous (fun y => by exact ((F y).extendedArrow a none none).iso.hom.f.val :
        Y → Matrix (Fin m) (Fin m) (CrossedProduct α))
      simp only [Cone.extendedArrow_new]
      exact V.continuous.subtype_val.snd.subtype_val
    · change Continuous (fun y => by exact ((F y).extendedArrow a none (some j)).iso.hom.f.val :
        Y → Matrix (Fin m) (Fin (n j)) (CrossedProduct α))
      simp only [Cone.extendedArrow_to]
      exact h j
    · change Continuous (fun y => by exact ((F y).extendedArrow a (some i) none).iso.hom.f.val :
        Y → Matrix (Fin (n i)) (Fin m) (CrossedProduct α))
      simp only [Cone.extendedArrow_from]
      exact h' i
    · change Continuous (fun y => by exact ((F y).extendedArrow a (some i) (some j)).iso.hom.f.val :
        Y → Matrix (Fin (n i)) (Fin (n j)) (CrossedProduct α))
      simp only [Cone.extendedArrow_old]
      exact (continuous_apply j).comp ((continuous_apply i).comp P.continuous.subtype_val.snd.subtype_val)
  have hc : Continuous fun y => (W y).val.2 := continuous_induced_rng.mpr hm
  exact continuous_induced_rng.mpr (hpos.prodMk hc)

theorem continuous_precomp [TopologicalSpace X] {K : Type} (f : K → J) :
    Continuous fun p : NerveCoordinates X n α => p.precomp f := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_pi fun i => (continuous_apply (⟨f i.1, i.2⟩ : Σ j, Fin (n j))).comp
      continuous_subtype_val.fst
  · have hc (i j : K) : Continuous fun p : NerveCoordinates X n α => p.val.2.val (f i) (f j) :=
      (continuous_apply (f j)).comp ((continuous_apply (f i)).comp continuous_subtype_val.snd.subtype_val)
    exact (continuous_pi fun i => continuous_pi fun j => hc i j).subtype_mk _

end Bost.CrossedProduct.NerveCoordinates
