module

public import Bost.KK.ScalarIndex.MatrixBlock

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped Classical BigOperators

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar Uniqueness _root_.Bost.KK.Group

universe u

variable {𝕜 : Type} [RCLike 𝕜] (B : Type u) [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  (ι κ : Type) [Fintype ι] [Fintype κ]

local notation "E" => copies (𝕜 := 𝕜) B ι
local notation "F" => copies (𝕜 := 𝕜) B κ
local notation "H" => freeModule (𝕜 := 𝕜) B ι
local notation "K" => freeModule (𝕜 := 𝕜) B κ
local notation "U" => Unitization 𝕜 B

def matrixReindex (e : ι ≃ κ) (p : Matrix ι ι U) : Matrix κ κ U := fun i j => p (e.symm i) (e.symm j)

omit [StarRing B] [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem matrixReindex_idem (e : ι ≃ κ) (p : Matrix ι ι U) (hp : p*p=p) :
    matrixReindex B ι κ e p*matrixReindex B ι κ e p=matrixReindex B ι κ e p := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  change ∑ k : κ,p (e.symm i) (e.symm k)*p (e.symm k) (e.symm j)=p (e.symm i) (e.symm j)
  calc
    _ = ∑ k : ι,p (e.symm i) k*p k (e.symm j) := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    _ = _ := congrArg (fun m : Matrix ι ι U => m (e.symm i) (e.symm j)) hp

theorem matrixReindex_adj (e : ι ≃ κ) (p : Matrix ι ι U) (x : (H).V) :
    freeReindexMap B ι κ e ((matrixAdj B ι p).val x) =
      (matrixAdj B κ (matrixReindex B ι κ e p)).val (freeReindexMap B ι κ e x) := by
  apply free_eq_of_proj B κ
  intro i
  rw [freeReindex_proj B ι κ e i,matrixAdj_proj B ι,matrixAdj_proj B κ]
  refine (Fintype.sum_equiv e _ _ fun j => ?_)
  change (unitizedAdj B (p (e.symm i) j)).val (Coproduct.proj E j x) =
    (unitizedAdj B (p (e.symm i) (e.symm (e j)))).val (Coproduct.proj F (e j) (freeReindexMap B ι κ e x))
  rw [freeReindex_proj B ι κ e (e j) x,e.symm_apply_apply]

theorem matrixReindex_projection (e : ι ≃ κ) (p : Matrix ι ι U) (hp : p*p=p) (x : (H).V) :
    freeReindexMap B ι κ e ((matrixProjection B ι p).val x) =
      (matrixProjection B κ (matrixReindex B ι κ e p)).val (freeReindexMap B ι κ e x) := by
  let U₀ := freeReindex (𝕜 := 𝕜) B ι κ e
  have hi : ∀ x y,(K).inner (U₀ x) (U₀ y)=(H).inner x y := freeReindex_inner B ι κ e
  let f := conjAdjRingHom U₀ hi
  let S := matrixAdjHom B κ (matrixReindex B ι κ e p)
  have hS : f S=matrixAdjHom B ι p := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro y
    apply U₀.injective
    change U₀ ((conjAdj U₀ hi S).val y) = _
    rw [conjAdj_val,apply_conjL]
    exact (matrixReindex_adj B ι κ e p y).symm
  have hunit : IsUnit (idempotentSymmetric S) := matrixSymmetric_isUnit B κ _ (matrixReindex_idem B ι κ e p hp)
  have horth : conjAdj U₀ hi (orthogonalIdempotent S) = matrixProjection B ι p := by
    rw [conjAdj_orthogonal U₀ hi S hunit]
    change orthogonalIdempotent (f S)=_
    rw [hS]
    rfl
  change U₀ ((matrixProjection B ι p).val x) = _
  rw [← horth,conjAdj_val,apply_conjL]
  rfl

end Bost.KK.ScalarIndex
