module

public import Bost.KK.ScalarIndex.FreeSum
public import Bost.KK.ScalarIndex.OrthogonalTransport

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
local notation "P" => copies (𝕜 := 𝕜) B (ι ⊕ κ)
local notation "L" => freeModule (𝕜 := 𝕜) B (ι ⊕ κ)
local notation "W" => sumModule (H) (K)
local notation "U" => Unitization 𝕜 B

omit [Fintype κ] in
theorem matrixAdj_proj (m : Matrix ι ι U) (i : ι) (x : (H).V) :
    Coproduct.proj E i ((matrixAdj B ι m).val x) =
      ∑ j : ι,(unitizedAdj B (m i j)).val (Coproduct.proj E j x) := by
  rw [matrixAdj_apply,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => Coproduct.proj_inj E i _
  · intro j _ hj
    rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => Coproduct.proj_inj_ne E hj.symm _

omit [Fintype κ] in
theorem free_eq_of_proj (x y : (H).V) (h : ∀ i, Coproduct.proj E i x=Coproduct.proj E i y) : x=y := by
  rw [← freeExpansion B ι x,← freeExpansion B ι y]
  exact Finset.sum_congr rfl fun i _ => congrArg (Coproduct.inj E i) (h i)

def matrixBlock (p : Matrix ι ι U) (q : Matrix κ κ U) : Matrix (ι⊕κ) (ι⊕κ) U :=
  Matrix.fromBlocks p 0 0 q

omit [StarRing B] [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem matrixBlock_idem (p : Matrix ι ι U) (q : Matrix κ κ U) (hp : p*p=p) (hq : q*q=q) :
    matrixBlock B ι κ p q * matrixBlock B ι κ p q = matrixBlock B ι κ p q := by
  rw [matrixBlock,Matrix.fromBlocks_multiply]
  simp [hp,hq]

theorem matrixBlock_adj (p : Matrix ι ι U) (q : Matrix κ κ U) (x : (L).V) :
    freeSplit B ι κ ((matrixAdj B (ι⊕κ) (matrixBlock B ι κ p q)).val x) =
      diagOp H K (matrixAdj B ι p).val (matrixAdj B κ q).val (freeSplit B ι κ x) := by
  apply SumSpace.ext
  · change freeSplitLeft B ι κ ((matrixAdj B (ι⊕κ) (matrixBlock B ι κ p q)).val x) =
      (matrixAdj B ι p).val (freeSplitLeft B ι κ x)
    apply free_eq_of_proj B ι
    intro i
    rw [freeSplitLeft_proj,matrixAdj_proj B (ι⊕κ),matrixAdj_proj B ι,Fintype.sum_sum_type]
    simp only [matrixBlock,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,map_zero]
    have hz : ∑ j : κ,(0 : (selfHilbertModule (𝕜 := 𝕜) (B := B)).adjointable).val (Coproduct.proj P (Sum.inr j) x) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rfl
    rw [hz,add_zero]
    exact Finset.sum_congr rfl fun j _ => congrArg ((unitizedAdj B (p i j)).val) (freeSplitLeft_proj B ι κ j x).symm
  · change freeSplitRight B ι κ ((matrixAdj B (ι⊕κ) (matrixBlock B ι κ p q)).val x) =
      (matrixAdj B κ q).val (freeSplitRight B ι κ x)
    apply free_eq_of_proj B κ
    intro i
    rw [freeSplitRight_proj,matrixAdj_proj B (ι⊕κ),matrixAdj_proj B κ,Fintype.sum_sum_type]
    simp only [matrixBlock,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,map_zero]
    have hz : ∑ j : ι,(0 : (selfHilbertModule (𝕜 := 𝕜) (B := B)).adjointable).val (Coproduct.proj P (Sum.inl j) x) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rfl
    rw [hz,zero_add]
    exact Finset.sum_congr rfl fun j _ => congrArg ((unitizedAdj B (q i j)).val) (freeSplitRight_proj B ι κ j x).symm

theorem blockAdj_idem (p : Matrix ι ι U) (q : Matrix κ κ U) (hp : p*p=p) (hq : q*q=q) :
    (diagAdj H K (matrixAdjHom B ι p,matrixAdjHom B κ q)) *
      (diagAdj H K (matrixAdjHom B ι p,matrixAdjHom B κ q)) =
      diagAdj H K (matrixAdjHom B ι p,matrixAdjHom B κ q) := by
  rw [← map_mul]
  congr 1
  apply Prod.ext
  · change matrixAdjHom B ι p*matrixAdjHom B ι p=matrixAdjHom B ι p
    rw [← map_mul,hp]
  · change matrixAdjHom B κ q*matrixAdjHom B κ q=matrixAdjHom B κ q
    rw [← map_mul,hq]

theorem blockProjection_adj (p : Matrix ι ι U) (q : Matrix κ κ U)
    (hp : p*p=p) (hq : q*q=q) (x : (L).V) :
    freeSplit B ι κ ((matrixProjection B (ι⊕κ) (matrixBlock B ι κ p q)).val x) =
      diagOp H K (matrixProjection B ι p).val (matrixProjection B κ q).val (freeSplit B ι κ x) := by
  let e := freeSplitIso (𝕜 := 𝕜) B ι κ
  have hi : ∀ x y,(W).inner (e x) (e y)=(L).inner x y := freeSplit_inner B ι κ
  let f := conjAdjRingHom e hi
  let S := diagAdj H K (matrixAdjHom B ι p,matrixAdjHom B κ q)
  have hS : f S = matrixAdjHom B (ι⊕κ) (matrixBlock B ι κ p q) := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro y
    apply e.injective
    change e ((conjAdj e hi S).val y) = _
    rw [conjAdj_val,apply_conjL]
    exact (matrixBlock_adj B ι κ p q y).symm
  have hunit : IsUnit (idempotentSymmetric S) := isUnit_idempotentSymmetric (adjointable_isCStar (W)) S
    (blockAdj_idem B ι κ p q hp hq)
  have horth : conjAdj e hi (orthogonalIdempotent S) = matrixProjection B (ι⊕κ) (matrixBlock B ι κ p q) := by
    rw [conjAdj_orthogonal e hi S hunit]
    change orthogonalIdempotent (f S)=_
    rw [hS]
    rfl
  have hprod : IsUnit (idempotentSymmetric (matrixAdjHom B ι p,matrixAdjHom B κ q)) :=
    (Prod.isUnit_iff).mpr ⟨matrixSymmetric_isUnit B ι p hp,matrixSymmetric_isUnit B κ q hq⟩
  have hdiag : orthogonalIdempotent S = diagAdj H K (matrixProjection B ι p,matrixProjection B κ q) := by
    have h := map_orthogonalIdempotent (diagAdj H K).toRingHom (fun t => map_star (diagAdj H K) t)
      (matrixAdjHom B ι p,matrixAdjHom B κ q) hprod
    have he : orthogonalIdempotent (matrixAdjHom B ι p,matrixAdjHom B κ q) =
        (matrixProjection B ι p,matrixProjection B κ q) := by
      apply Prod.ext
      · exact map_orthogonalIdempotent (RingHom.fst _ _) (fun _ => rfl) _ hprod
      · exact map_orthogonalIdempotent (RingHom.snd _ _) (fun _ => rfl) _ hprod
    rw [he] at h
    exact h.symm
  rw [hdiag] at horth
  change e ((matrixProjection B (ι⊕κ) (matrixBlock B ι κ p q)).val x) = _
  rw [← horth,conjAdj_val,apply_conjL]
  rfl

end Bost.KK.ScalarIndex
