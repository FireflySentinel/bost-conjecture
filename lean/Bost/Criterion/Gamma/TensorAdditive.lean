module

public import Bost.Criterion.Gamma.TensorExact

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace Bost.Criterion.Gamma

open KK KK.External OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] (D : Obj.{u} ℂ G)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem functor_map_add_of_diagonal {C E : Type*} [Category C] [Preadditive C] [Category E]
    [Preadditive E] (L : C ⥤ E) {X Y P : C} (δ l r : X ⟶ P) (p q : P ⟶ X)
    (hlp : l ≫ p = 𝟙 X) (hlq : l ≫ q = 0) (hrp : r ≫ p = 0) (hrq : r ≫ q = 𝟙 X)
    (hδp : δ ≫ p = 𝟙 X) (hδq : δ ≫ q = 𝟙 X) (hd : L.map δ = L.map l + L.map r) (x y : X ⟶ Y) :
    L.map (x + y) = L.map x + L.map y := by
  obtain ⟨w, hw⟩ : ∃ w : P ⟶ Y, w = p ≫ x + q ≫ y := ⟨_, rfl⟩
  have h₁ : δ ≫ w = x + y := by
    rw [hw, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hδp, hδq, Category.id_comp,
      Category.id_comp]
  have h₂ : l ≫ w = x := by
    rw [hw, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hlp, hlq, Category.id_comp,
      Limits.zero_comp, add_zero]
  have h₃ : r ≫ w = y := by
    rw [hw, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hrp, hrq, Category.id_comp,
      Limits.zero_comp, zero_add]
  calc
    L.map (x + y) = L.map δ ≫ L.map w := by rw [← h₁, L.map_comp]
    _ = L.map l ≫ L.map w + L.map r ≫ L.map w := by rw [hd, Preadditive.add_comp]
    _ = L.map x + L.map y := by rw [← L.map_comp, ← L.map_comp, h₂, h₃]

theorem tensorRight_map_diagonal (X : StarObj.{u} ℂ G) :
    (tensorRight D).map (ofHom (Diagonal.diag X)) =
      (tensorRight D).map (ofHom (Diagonal.left X)) +
        (tensorRight D).map (ofHom (Diagonal.right X)) := by
  have h := Diagonal.diagonal_eq (tensorRightStar (D : StarObj.{u} ℂ G) ⋙ KK.toKK)
    (tensorRight_splitExact D) X
  exact (tensorClassMap_ofHom D (Diagonal.diag X)).trans (h.trans (congrArg₂ (· + ·)
    (tensorClassMap_ofHom D (Diagonal.left X)).symm
    (tensorClassMap_ofHom D (Diagonal.right X)).symm))

theorem tensorRight_map_add {X Y : Obj.{u} ℂ G} (x y : X ⟶ Y) :
    (tensorRight D).map (x + y) = (tensorRight D).map x + (tensorRight D).map y := by
  let X' : StarObj.{u} ℂ G := X
  have ll : (Diagonal.left X').comp (Diagonal.fst X') = EquivHom.id X :=
    EquivHom.ext fun _ => rfl
  have rr : (Diagonal.right X').comp (Diagonal.snd X') = EquivHom.id X :=
    EquivHom.ext fun _ => rfl
  have lr : (Diagonal.left X').comp (Diagonal.snd X') = EquivHom.zero X X :=
    EquivHom.ext fun _ => rfl
  have rl : (Diagonal.right X').comp (Diagonal.fst X') = EquivHom.zero X X :=
    EquivHom.ext fun _ => rfl
  have hd₁ : (Diagonal.diag X').comp (Diagonal.fst X') = EquivHom.id X :=
    EquivHom.ext fun _ => rfl
  have hd₂ : (Diagonal.diag X').comp (Diagonal.snd X') = EquivHom.id X :=
    EquivHom.ext fun _ => rfl
  exact functor_map_add_of_diagonal (tensorRight D)
    (ofHom (Diagonal.diag X')) (ofHom (Diagonal.left X')) (ofHom (Diagonal.right X'))
    (ofHom (Diagonal.fst X')) (ofHom (Diagonal.snd X'))
    ((ofHom_comp _ _).symm.trans ((congrArg ofHom ll).trans (ofHom_id _)))
    ((ofHom_comp _ _).symm.trans ((congrArg ofHom lr).trans (ofHom_zero _ _)))
    ((ofHom_comp _ _).symm.trans ((congrArg ofHom rl).trans (ofHom_zero _ _)))
    ((ofHom_comp _ _).symm.trans ((congrArg ofHom rr).trans (ofHom_id _)))
    ((ofHom_comp _ _).symm.trans ((congrArg ofHom hd₁).trans (ofHom_id _)))
    ((ofHom_comp _ _).symm.trans ((congrArg ofHom hd₂).trans (ofHom_id _)))
    (tensorRight_map_diagonal D X') x y

end Bost.Criterion.Gamma
