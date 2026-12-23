module

public import Bost.CoefficientAssembly.TransportIdempotents
public import Bost.Proper.ControlledCells

@[expose] public section

noncomputable section
open scoped Classical
open CategoryTheory CategoryTheory.Idempotents

namespace Bost.CrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
variable [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
variable {α : IsometricAction 𝕜 G A} {J : Type} (n : J → ℕ)

abbrev NerveCoefficients (α : IsometricAction 𝕜 G A) :=
  {c : ∀ i j : J, Matrix (Fin (n i)) (Fin (n j)) (CrossedProduct α) //
    ∀ i j k, c i j * c j k = c i k}

variable {n}

def nerveArrow (c : NerveCoefficients n α) (i : Σ j, Fin (n j)) (g : G) (j : Σ j, Fin (n j)) : Prop :=
  c.val i.1 j.1 i.2 j.2 g ≠ 0

theorem isClosed_nerveArrow_zero (i j : Σ a, Fin (n a)) (g : G) :
    IsClosed {c : NerveCoefficients n α | ¬ nerveArrow c i g j} := by
  simp only [nerveArrow, not_not]
  exact isClosed_eq ((continuous_eval (α := α) g).comp
    (((continuous_apply j.1).comp ((continuous_apply i.1).comp continuous_subtype_val)).matrix_elem i.2 j.2))
    continuous_const

variable {X : Type*} [MulAction G X]

abbrev NerveCoordinates (X : Type*) [MulAction G X] (n : J → ℕ) (α : IsometricAction 𝕜 G A) :=
  {p : ((Σ j, Fin (n j)) → X) × NerveCoefficients n α //
    ∀ i g j, nerveArrow p.2 i g j → p.1 i = g • p.1 j}

abbrev NerveCoordinates.vertex (p : NerveCoordinates X n α) (i : J) : TransportIdempotents α X :=
  ⟨⟨⟨n i, fun j => p.val.1 ⟨i, j⟩⟩, ⟨p.val.2.val i i, fun r s g h => p.property ⟨i, r⟩ g ⟨i, s⟩ h⟩,
    Subtype.ext (p.val.2.property i i i)⟩⟩

def NerveCoordinates.transition (p : NerveCoordinates X n α) (i j : J) : p.vertex j ⟶ p.vertex i :=
  transportIsoEquiv.symm ⟨(p.val.2.val i j, p.val.2.val j i),
    fun r s g h => p.property ⟨i, r⟩ g ⟨j, s⟩ h,
    fun r s g h => p.property ⟨j, r⟩ g ⟨i, s⟩ h,
    by
      change p.val.2.val i i * (p.val.2.val i j * p.val.2.val j j) = p.val.2.val i j
      rw [p.val.2.property i j j, p.val.2.property i i j],
    by
      change p.val.2.val j j * (p.val.2.val j i * p.val.2.val i i) = p.val.2.val j i
      rw [p.val.2.property j i i, p.val.2.property j j i],
    p.val.2.property j i j, p.val.2.property i j i⟩

theorem NerveCoordinates.comp_transition (p : NerveCoordinates X n α) (i j k : J) :
    p.transition j k ≫ p.transition i j = p.transition i k := by
  apply Core.hom_ext
  apply Karoubi.hom_ext
  apply Subtype.ext
  exact p.val.2.property i j k

theorem NerveCoordinates.id_transition (p : NerveCoordinates X n α) (i : J) :
    p.transition i i = 𝟙 (p.vertex i) := rfl

abbrev NerveCoordinates.diagram [Preorder J] (p : NerveCoordinates X n α) : J ⥤ TransportIdempotents α X where
  obj := p.vertex
  map {i j} _ := p.transition j i
  map_id := p.id_transition
  map_comp _ _ := (p.comp_transition _ _ _).symm

def NerveCoordinates.precomp {K : Type} (p : NerveCoordinates X n α) (f : K → J) :
    NerveCoordinates X (n ∘ f) α :=
  ⟨(fun i => p.val.1 ⟨f i.1, i.2⟩,
    ⟨fun i j => p.val.2.val (f i) (f j), fun i j k => p.val.2.property (f i) (f j) (f k)⟩),
    fun i g j h => p.property ⟨f i.1, i.2⟩ g ⟨f j.1, j.2⟩ h⟩

@[simp] theorem NerveCoordinates.precomp_id (p : NerveCoordinates X n α) : p.precomp id = p := rfl

@[simp] theorem NerveCoordinates.precomp_comp {K L : Type} (p : NerveCoordinates X n α)
    (f : K → J) (g : L → K) : (p.precomp f).precomp g = p.precomp (f ∘ g) := rfl

section OrderBot

variable [Preorder J] [OrderBot J]

def extension (F : J ⥤ TransportIdempotents α X) (i j : J) : F.obj j ⟶ F.obj i :=
  Groupoid.inv (F.map (homOfLE (bot_le : ⊥ ≤ j))) ≫ F.map (homOfLE (bot_le : ⊥ ≤ i))

theorem extension_comp (F : J ⥤ TransportIdempotents α X) (i j k : J) :
    extension F j k ≫ extension F i j = extension F i k := by
  simp [extension, Category.assoc]

private theorem extension_forward (F : J ⥤ TransportIdempotents α X) {i j : J} (f : i ⟶ j) :
    extension F j i = F.map f := by
  have h : homOfLE (bot_le : ⊥ ≤ i) ≫ f = homOfLE (bot_le : ⊥ ≤ j) := Subsingleton.elim _ _
  rw [extension, ← h, Functor.map_comp, ← Category.assoc]
  simp

abbrev NerveCoordinates.ofDiagram (F : J ⥤ TransportIdempotents α X) :
    NerveCoordinates X (fun i => (F.obj i).of.X.size) α :=
  ⟨(fun i => (F.obj i.1).of.X.position i.2,
    ⟨fun i j => (extension F i j).iso.hom.f.val,
      fun i j k => (congrArg (fun f => f.iso.hom.f.val) (extension_comp F i j k))⟩),
    fun i g j h => (extension F i.1 j.1).iso.hom.f.property i.2 j.2 g h⟩

@[simp] theorem NerveCoordinates.ofDiagram_diagram (p : NerveCoordinates X n α) :
    ofDiagram p.diagram = p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  apply Subtype.ext
  funext i j
  have he : extension p.diagram i j = p.transition i j := by
    change Groupoid.inv (p.transition j ⊥) ≫ p.transition i ⊥ = p.transition i j
    rw [← p.comp_transition i j ⊥, ← Category.assoc]
    simp
  exact congrArg (fun a => a.iso.hom.f.val) he

private theorem core_eqToHom {C : Type*} [Category C] {p q : Core C} (h : p = q) :
    (eqToHom h).iso.hom = eqToHom (congrArg Core.of h) := by
  cases h
  rfl

@[simp] theorem NerveCoordinates.diagram_ofDiagram (F : J ⥤ TransportIdempotents α X) :
    (ofDiagram F).diagram = F := by
  have hp_val (i : J) : ((ofDiagram F).vertex i).of.p.val = (F.obj i).of.p.val := by
    have h := extension_forward F (𝟙 i)
    rw [CategoryTheory.Functor.map_id] at h
    exact congrArg (fun a => a.iso.hom.f.val) h
  have ho (i : J) : (ofDiagram F).diagram.obj i = F.obj i := by
    change Core.mk _ = _
    have hp : ((ofDiagram F).vertex i).of = (F.obj i).of := by
      refine Karoubi.ext (P := ((ofDiagram F).vertex i).of) (Q := (F.obj i).of) rfl ?_
      change ((ofDiagram F).vertex i).of.p ≫ 𝟙 (F.obj i).of.X =
        𝟙 (F.obj i).of.X ≫ (F.obj i).of.p
      with_unfolding_all rw [Category.comp_id, Category.id_comp]
      exact Subtype.ext (hp_val i)
    exact congrArg Core.mk hp
  refine CategoryTheory.Functor.ext ho ?_
  intro i j f
  apply Core.hom_ext
  apply Karoubi.hom_ext
  apply Subtype.ext
  have h : (extension F j i).iso.hom.f.val = (F.map f).iso.hom.f.val :=
    congrArg (fun a => a.iso.hom.f.val) (extension_forward F f)
  simp only [coreCategory_comp_iso, Iso.trans_hom, Karoubi.comp_f, transport_comp_val,
    core_eqToHom, Karoubi.eqToHom_f]
  with_unfolding_all
    change (extension F j i).iso.hom.f.val =
      (1 * (F.obj j).of.p.val) * (F.map f).iso.hom.f.val * (1 * ((ofDiagram F).vertex i).of.p.val)
    rw [h, one_mul, one_mul, hp_val, Matrix.mul_assoc]
    simpa only [transport_comp_val, Matrix.mul_assoc] using
      (congrArg Subtype.val (F.map f).iso.hom.comm).symm

def nerveCoordinatesEquiv : (Σ n : J → ℕ, NerveCoordinates X n α) ≃ (J ⥤ TransportIdempotents α X) where
  toFun p := p.2.diagram
  invFun F := ⟨fun i => (F.obj i).of.X.size, NerveCoordinates.ofDiagram F⟩
  left_inv := fun ⟨_, p⟩ => Sigma.ext rfl (heq_of_eq p.ofDiagram_diagram)
  right_inv := NerveCoordinates.diagram_ofDiagram

end OrderBot

def nervePositionEvaluation [Finite (Σ j, Fin (n j))] [Nonempty (Σ j, Fin (n j))] :
    Proper.Controlled.Realization (nerveArrow (α := α) (n := n)) ≃
      NerveCoordinates (Proper.Simplex G) n α :=
  Proper.Controlled.evaluationEquiv _

theorem continuous_nervePosition_invert [Finite (Σ j, Fin (n j))] [Nonempty (Σ j, Fin (n j))]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {x : Z → Proper.Controlled (nerveArrow (α := α) (n := n))} (hx : Continuous x) :
    Continuous ((nervePositionEvaluation (α := α) (n := n)).symm ∘ x) :=
  Proper.Controlled.continuous_inverse_compact _ (fun i g j => isClosed_nerveArrow_zero i j g) hx

instance emptyNerveCoordinates [IsEmpty (Σ j, Fin (n j))] : Unique (NerveCoordinates X n α) where
  default := ⟨(isEmptyElim, ⟨fun _ _ => 0, fun _ _ _ => Matrix.zero_mul _⟩), fun i => isEmptyElim i⟩
  uniq p := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact isEmptyElim i
    · apply Subtype.ext
      funext i j r s
      exact isEmptyElim (⟨i, r⟩ : Σ j, Fin (n j))

end Bost.CrossedProduct
