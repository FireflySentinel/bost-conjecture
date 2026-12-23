module

public import Bost.Graph.Cells.Family
public import Bost.Analytic.NonUnitalKFinitePi
public import Bost.KTheory.Matrix

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open scoped Classical Matrix.Norms.Operator
open Bost.Analytic

namespace Bost.Graph.Cells.Stab

universe v

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]

def reindexHom {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]
    (e : κ ≃ τ) : Matrix κ κ B →ₙₐ[ℂ] Matrix τ τ B where
  toFun m := m.submatrix e.symm e.symm
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' m n := (Matrix.submatrix_mul_equiv m n e.symm e.symm e.symm).symm

omit [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
theorem continuous_reindexHom {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]
    (e : κ ≃ τ) : Continuous (reindexHom (B := B) e) :=
  continuous_id.matrix_submatrix e.symm e.symm

omit [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
theorem reindexHom_symm {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]
    (e : κ ≃ τ) (m : Matrix κ κ B) : reindexHom e.symm (reindexHom e m) = m := by
  apply Matrix.ext
  intro r s
  change m (e.symm (e r)) (e.symm (e s)) = m r s
  rw [e.symm_apply_apply, e.symm_apply_apply]

theorem matrixStable : MatrixStable.{v} := by
  intro B _ _ _ _ _ κ _ _ hB j
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have : Subsingleton (Matrix κ κ B) := ⟨fun a b => Matrix.ext fun i => isEmptyElim i⟩
    have h := subsingleton_nonUnitalK_of_subsingleton (𝕜 := ℂ) (A := Matrix κ κ B) j
    exact h
  · have : NeZero (Fintype.card κ) := ⟨Fintype.card_ne_zero⟩
    have hB' := hB j
    let e := Fintype.equivFin κ
    have hb := Bost.KTheory.matrix_stability (𝕜 := ℂ) (A := B) (Fintype.card κ) j
    have hSurj := hb.2
    have hS := @Function.Surjective.subsingleton
      (NonUnitalK ℂ (I := B) j)
      (NonUnitalK ℂ (I := Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) B) j)
      (nonUnitalKComparisonMap (Bost.KTheory.corner (𝕜 := ℂ) (A := B) (Fintype.card κ))
        (Bost.KTheory.continuous_corner (Fintype.card κ)) j)
    have hFin : Subsingleton (NonUnitalK ℂ
        (I := Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) B) j) := by
      exact @hS hB' hSurj
    have hR := @subsingleton_of_retract (Matrix κ κ B) (Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) B)
      (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
      (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
      (reindexHom e) (reindexHom e.symm) (continuous_reindexHom e) (continuous_reindexHom e.symm)
      (reindexHom_symm e) j
    exact @hR hFin

end Bost.Graph.Cells.Stab
