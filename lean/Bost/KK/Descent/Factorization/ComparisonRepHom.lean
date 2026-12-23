module

public import Bost.KK.Descent.Factorization.CycleAlgebraAction
public import Bost.KK.Descent.Factorization.ComparisonMatrix
public import Bost.KK.Descent.Factorization.TripleModule

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar
open TripleModule

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

section BlockHom
variable {𝕜' L C D' : Type*} [CommSemiring 𝕜'] [NonUnitalRing L] [NonUnitalRing C] [Ring D']
  [StarRing L] [StarRing C] [StarRing D']
  [Module 𝕜' L] [Module 𝕜' C] [Module 𝕜' D']

def comparisonBlockHom (entry : L → Fin 2 → Fin 2 → C)
    (zeroEntry : ∀ i j, entry 0 i j=0)
    (addEntry : ∀ a b i j, entry (a+b) i j=entry a i j+entry b i j)
    (mulEntry : ∀ a b i j, entry (a*b) i j=∑ k, entry a i k*entry b k j)
    (smulEntry : ∀ (r : 𝕜') a i j, entry (r • a) i j=r • entry a i j)
    (starEntry : ∀ a i j, entry (star a) i j=star (entry a j i))
    (r : C →⋆ₙₐ[𝕜'] D') : L × D' →⋆ₙₐ[𝕜'] Matrix (Fin 3) (Fin 3) D' where
  toFun a := comparisonRep a.2 (r (entry a.1 0 0)) (r (entry a.1 0 1)) (r (entry a.1 1 0)) (r (entry a.1 1 1))
  map_zero' := by simp only [Prod.snd_zero,Prod.fst_zero,zeroEntry,map_zero,comparisonRep_zero]
  map_add' a b := by simp only [Prod.snd_add,Prod.fst_add,addEntry,map_add,comparisonRep_add]
  map_mul' a b := by
    change comparisonRep (a.2*b.2)
      (r (entry (a.1*b.1) 0 0)) (r (entry (a.1*b.1) 0 1)) (r (entry (a.1*b.1) 1 0)) (r (entry (a.1*b.1) 1 1)) = _
    simp only [mulEntry,Fin.sum_univ_two,map_add,map_mul,comparison_product]
  map_smul' k a := by
    change comparisonRep (k • a.2)
      (r (entry (k • a.1) 0 0)) (r (entry (k • a.1) 0 1)) (r (entry (k • a.1) 1 0)) (r (entry (k • a.1) 1 1)) = _
    simp only [smulEntry,map_smul,comparisonRep_smul,MonoidHom.id_apply]
  map_star' a := by
    change comparisonRep (star a.2) _ _ _ _ = _
    simp only [Prod.fst_star,starEntry,map_star,comparisonRep_star]
    rfl

end BlockHom

section MatrixHom
variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] (N : HilbertModule 𝕜 B)

def tripleMatrixHom : Matrix (Fin 3) (Fin 3) N.adjointable →⋆ₙₐ[𝕜]
    ↥((Group.sumModule N (Group.sumModule N N)).adjointable) where
  toFun := matrix N
  map_zero' := matrix_zero N
  map_add' := matrix_add N
  map_mul' := matrix_mul N
  map_smul' := matrix_smul N
  map_star' A := (matrix_star N A).symm

end MatrixHom


end Bost.KK.Factorization
