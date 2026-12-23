module

public import Bost.Criterion.Diagonal

@[expose] public section

noncomputable section
open CategoryTheory

namespace Bost.KK

open Analytic Statement Bost.KK.Group Criterion.Diagonal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

def swapSecond (B : Type u) [NonUnitalNormedRing B] [NormedSpace 𝕜 B] :
    ((B × B) × B × B) ≃L[𝕜] ((B × B) × B × B) where
  toFun x := ((x.1.1, x.2.2), x.2.1, x.1.2)
  invFun x := ((x.1.1, x.2.2), x.2.1, x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (X : StarObj.{u} 𝕜 G)

abbrev pairZero (X : StarObj.{u} 𝕜 G) : X ⟶ pair X := EquivHom.zero X (pair X)

def diagonalEquiv :
    letI : Fact (IsCStar 𝕜 (pair X : Obj.{u} 𝕜 G).alg.carrier) :=
      ⟨(pair X : Obj.{u} 𝕜 G).admissible.2.1⟩
    CycleEquiv
      (sumCycleC (selfCycle (diag X)) (selfCycle (pairZero X))).toKasparovCycle
      (sumCycleC (selfCycle (left X)) (selfCycle (right X))).toKasparovCycle := by
  letI : Fact (IsCStar 𝕜 (pair X : Obj.{u} 𝕜 G).alg.carrier) :=
    ⟨(pair X : Obj.{u} 𝕜 G).admissible.2.1⟩
  let M := selfHilbertModule (𝕜 := 𝕜) (B := (pair X : Obj.{u} 𝕜 G).alg.carrier)
  let e := sumCoordL M M
  let r := e.trans ((swapSecond (𝕜 := 𝕜) (X : Obj.{u} 𝕜 G).alg.carrier).trans e.symm)
  refine ⟨r, fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ => rfl, ?_, fun _ => rfl⟩
  · intro a b
    exact Prod.ext rfl (add_comm (star a.2.2 * b.2.2) (star a.1.2 * b.1.2))
  · intro a z
    rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem homSum {U V : Obj.{u} 𝕜 G} [Fact (IsCStar 𝕜 V.alg.carrier)]
    (p q r s : EquivHom U V)
    (h : CycleEquiv (sumCycleC (selfCycle p) (selfCycle q)).toKasparovCycle
      (sumCycleC (selfCycle r) (selfCycle s)).toKasparovCycle) :
    ofHom p + ofHom q = ofHom r + ofHom s := by
  rw [ofHom_eq_cls_selfCycle, ofHom_eq_cls_selfCycle, ofHom_eq_cls_selfCycle,
    ofHom_eq_cls_selfCycle, cls_add_cls, cls_add_cls]
  exact h.mk_eq

theorem diagonal_class : toKK.map (diag X) = toKK.map (left X) + toKK.map (right X) := by
  let : Fact (IsCStar 𝕜 (pair X : Obj.{u} 𝕜 G).alg.carrier) :=
    ⟨(pair X : Obj.{u} 𝕜 G).admissible.2.1⟩
  have h0 : toKK.map (pairZero X) = 0 := ofHom_zero _ _
  rw [← add_zero (toKK.map (diag X)), ← h0]
  exact homSum (U := X) (V := pair X) (diag X) (pairZero X) (left X) (right X) (diagonalEquiv X)

theorem ofHom_pair (Y : StarObj.{u} 𝕜 G) (f : pair X ⟶ Y) :
    toKK.map (diag X ≫ f) = toKK.map (left X ≫ f) + toKK.map (right X ≫ f) := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, diagonal_class, Preadditive.add_comp]

end Bost.KK
