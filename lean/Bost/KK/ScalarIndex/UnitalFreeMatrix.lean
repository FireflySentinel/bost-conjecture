module

public import Bost.KK.ScalarIndex.FreeMatrix
public import Bost.KK.RealCStar.IdempotentOrthogonal

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped Classical

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar

universe u

variable {𝕜 : Type} [RCLike 𝕜]
  (B : Type u) [NormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] (ι : Type) [Fintype ι]

local notation "H" => freeModule (𝕜 := 𝕜) B ι
local notation "E" => copies (𝕜 := 𝕜) B ι
local notation "D" => HilbertModule.adjointable H

def unitalMatrixAdj : Matrix ι ι B →+* D where
  toFun a := matrixAdjHom B ι (matrixInclude B ι a)
  map_zero' := by
    rw [show matrixInclude (𝕜 := 𝕜) B ι 0=0 from Matrix.ext (fun _ _ =>
      map_zero (Unitization.inrNonUnitalStarAlgHom 𝕜 B)),map_zero]
  map_add' a b := by
    have h : matrixInclude (𝕜 := 𝕜) B ι (a+b)=matrixInclude B ι a+matrixInclude B ι b :=
      Matrix.ext fun i j => by
        change Unitization.inrNonUnitalStarAlgHom 𝕜 B (a i j + b i j) =
          Unitization.inrNonUnitalStarAlgHom 𝕜 B (a i j) + Unitization.inrNonUnitalStarAlgHom 𝕜 B (b i j)
        exact map_add _ _ _
    rw [h, map_add]
  map_mul' a b := by
    rw [show matrixInclude (𝕜 := 𝕜) B ι (a*b)=matrixInclude B ι a*matrixInclude B ι b from Matrix.map_mul,map_mul]
  map_one' := by
    apply Subtype.ext
    apply Coproduct.ext E
    intro j b
    change (matrixAdjHom B ι (matrixInclude (𝕜 := 𝕜) B ι 1)).val (Coproduct.inj E j b)=Coproduct.inj E j b
    rw [matrixInclude_inj,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [Matrix.one_apply_eq,one_mul]
    · intro k _ hk
      rw [Matrix.one_apply_ne hk,zero_mul,map_zero]

theorem unitalMatrixAdj_star (m : Matrix ι ι B) :
    unitalMatrixAdj (𝕜 := 𝕜) B ι (star m)=star (unitalMatrixAdj B ι m) := by
  change matrixAdj B ι (matrixInclude B ι (star m))=star (matrixAdj B ι (matrixInclude B ι m))
  rw [← matrixAdj_star]
  congr 1
  exact Matrix.ext fun i j => map_star (Unitization.inrNonUnitalStarAlgHom 𝕜 B) (m j i)

private def unitalAdjEntry (T : D) : Matrix ι ι B :=
  fun i j => Coproduct.proj E i (T.val (Coproduct.inj E j 1))

private theorem unitalMatrixAdj_entry (T : D) :
    unitalMatrixAdj B ι (unitalAdjEntry B ι T)=T := by
  apply Subtype.ext
  apply Coproduct.ext E
  intro j b
  change (matrixAdjHom B ι (matrixInclude B ι (unitalAdjEntry B ι T))).val (Coproduct.inj E j b) =
    T.val (Coproduct.inj E j b)
  rw [matrixInclude_inj]
  have h := ((H).isAdjoint_star T).rightLinear (Coproduct.inj E j 1) b
  rw [Coproduct.right_inj] at h
  change T.val (Coproduct.inj E j ((1 : B)*b))=(H).right b (T.val (Coproduct.inj E j 1)) at h
  rw [one_mul] at h
  rw [h,← freeExpansion B ι ((H).right b (T.val (Coproduct.inj E j 1)))]
  exact Finset.sum_congr rfl fun i _ => by rw [freeProj_right]; rfl

private theorem unitalAdjEntry_matrix (m : Matrix ι ι B) :
    unitalAdjEntry B ι (unitalMatrixAdj (𝕜 := 𝕜) B ι m)=m := by
  apply Matrix.ext
  intro i j
  change Coproduct.proj E i ((matrixAdjHom B ι (matrixInclude B ι m)).val (Coproduct.inj E j 1))=m i j
  rw [matrixInclude_inj,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Coproduct.proj_inj,mul_one]
  · intro k _ hk
    exact Coproduct.proj_inj_ne E (Ne.symm hk) _

def unitalMatrixEquiv : Matrix ι ι B ≃+* D :=
  RingEquiv.ofBijective (unitalMatrixAdj (𝕜 := 𝕜) B ι)
    (by exact ⟨Function.LeftInverse.injective (unitalAdjEntry_matrix (𝕜 := 𝕜) B ι),
      fun T => ⟨unitalAdjEntry B ι T,unitalMatrixAdj_entry B ι T⟩⟩)

theorem unitalMatrixEquiv_star (m : Matrix ι ι B) :
    unitalMatrixEquiv (𝕜 := 𝕜) B ι (star m)=star (unitalMatrixEquiv B ι m) :=
  unitalMatrixAdj_star B ι m

theorem unitalMatrixAdj_compact (T : D) : T.val ∈ (H).compactOperators := by
  obtain ⟨m,rfl⟩ := (unitalMatrixEquiv (𝕜 := 𝕜) B ι).surjective T
  exact matrixAdj_mem_compact B ι (matrixInclude (𝕜 := 𝕜) B ι m) (fun _ _ => rfl)

include 𝕜 in
theorem unitalMatrixOrthogonalize_isUnit (m : Matrix ι ι B) (hm : m*m=m) :
    IsUnit (idempotentSymmetric m) := by
  let e := unitalMatrixEquiv (𝕜 := 𝕜) B ι
  apply (isUnit_map_iff e (idempotentSymmetric m)).mp
  have h : e (idempotentSymmetric m)=idempotentSymmetric (e m) := by
    simp only [idempotentSymmetric,map_sub,map_add,map_one]
    rw [unitalMatrixEquiv_star]
  rw [h]
  apply isUnit_idempotentSymmetric (adjointable_isCStar H)
  rw [← map_mul,hm]

end Bost.KK.ScalarIndex
