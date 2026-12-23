module

public import Bost.KK.ScalarIndex.UnitalFreeMatrix
public import Bost.KK.ScalarIndex.UnitizationObject
public import Bost.KK.Descent.Factorization.Kernel

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped Classical

namespace Bost.KK.ScalarIndex

open Analytic Statement Factorization RealCStar

universe u v

section MatrixMap

variable {R A A' : Type*} [Monoid R]
  [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [Star A]
  [NonUnitalNonAssocSemiring A'] [DistribMulAction R A'] [Star A']
  {ι : Type} [Fintype ι]

def matrixStarMap (f : A →⋆ₙₐ[R] A') : Matrix ι ι A →⋆ₙₐ[R] Matrix ι ι A' where
  toFun a := a.map f
  map_zero' := Matrix.ext fun _ _ => map_zero f
  map_add' a b := Matrix.ext fun i j => map_add f (a i j) (b i j)
  map_mul' _ _ := Matrix.map_mul
  map_smul' r a := Matrix.ext fun i j => map_smul f r (a i j)
  map_star' a := Matrix.ext fun i j => map_star f (a j i)

end MatrixMap

section BijectiveTransport

variable {R A A' B B' : Type*} [Monoid R]
  {sA : NonUnitalNonAssocSemiring A} {mA : DistribMulAction R A} {tA : Star A}
  {sA' : NonUnitalNonAssocSemiring A'} {mA' : DistribMulAction R A'} {tA' : Star A'}
  {sB : NonUnitalNonAssocSemiring B} {mB : DistribMulAction R B} {tB : Star B}
  {sB' : NonUnitalNonAssocSemiring B'} {mB' : DistribMulAction R B'} {tB' : Star B'}
  (g : A →⋆ₙₐ[R] A') (hg : Function.Bijective g) (m : A →⋆ₙₐ[R] B) (k : B →⋆ₙₐ[R] B')

def bijectiveStarTransport : A' →⋆ₙₐ[R] B' where
  toFun x := k (m (Function.surjInv hg.surjective x))
  map_zero' := by
    have h : Function.surjInv hg.surjective 0 = 0 :=
      hg.injective (by rw [Function.surjInv_eq hg.surjective,map_zero])
    rw [h,map_zero,map_zero]
  map_add' x y := by
    have h : Function.surjInv hg.surjective (x+y) =
        Function.surjInv hg.surjective x + Function.surjInv hg.surjective y := hg.injective (by
      rw [map_add,Function.surjInv_eq hg.surjective,Function.surjInv_eq hg.surjective,
        Function.surjInv_eq hg.surjective])
    rw [h,map_add,map_add]
  map_mul' x y := by
    have h : Function.surjInv hg.surjective (x*y) =
        Function.surjInv hg.surjective x * Function.surjInv hg.surjective y := hg.injective (by
      rw [map_mul,Function.surjInv_eq hg.surjective,Function.surjInv_eq hg.surjective,
        Function.surjInv_eq hg.surjective])
    rw [h,map_mul,map_mul]
  map_smul' r x := by
    have h : Function.surjInv hg.surjective (r • x) = r • Function.surjInv hg.surjective x :=
      hg.injective (by
        rw [map_smul,Function.surjInv_eq hg.surjective,Function.surjInv_eq hg.surjective])
    rw [h,map_smul,map_smul]
    rfl
  map_star' x := by
    have h : Function.surjInv hg.surjective (star x) = star (Function.surjInv hg.surjective x) :=
      hg.injective (by
        rw [map_star,Function.surjInv_eq hg.surjective,Function.surjInv_eq hg.surjective])
    rw [h,map_star,map_star]

theorem bijectiveStarTransport_apply (a : A) : bijectiveStarTransport g hg m k (g a) = k (m a) :=
  congrArg (fun z => k (m z)) (Function.leftInverse_surjInv hg a)

end BijectiveTransport

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B] (ι : Type) [Fintype ι]

section CompactMap

variable (C : Type u) [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C]
  [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
  [Fact (IsCStar 𝕜 C)] [SeparableSpace C]

def freeCompactStarHom (f : B →⋆ₙₐ[𝕜] C) :
    (freeCompactObj (𝕜 := 𝕜) (G := G) B ι).alg.carrier →⋆ₙₐ[𝕜] (freeCompactObj (𝕜 := 𝕜) (G := G) C ι).alg.carrier :=
  bijectiveStarTransport (compactMatrixHom (G := G) B ι)
    ⟨compactMatrix_injective B ι,compactMatrix_surjective B ι⟩ (matrixStarMap f) (compactMatrixHom (G := G) C ι)

theorem freeCompactObj_action (g : G) (T : (freeCompactObj (𝕜 := 𝕜) (G := G) B ι).alg.carrier) :
    (freeCompactObj (𝕜 := 𝕜) (G := G) B ι).alg.action g T=T :=
  Subtype.ext (trivialModule_translate B ι G g T.val)

def freeCompactMap (f : B →⋆ₙₐ[𝕜] C) : EquivHom (freeCompactObj (𝕜 := 𝕜) (G := G) B ι) (freeCompactObj (𝕜 := 𝕜) (G := G) C ι) where
  toHom := freeCompactStarHom (G := G) B ι C f
  equivariant g T := (congrArg (freeCompactStarHom (G := G) B ι C f) (freeCompactObj_action B ι g T)).trans
    (freeCompactObj_action C ι g _).symm

theorem freeCompactMap_ofMatrix (f : B →⋆ₙₐ[𝕜] C) (a : Matrix ι ι B) :
    (freeCompactMap (G := G) B ι C f).toHom (compactOfMatrix (G := G) B ι a) =
      compactOfMatrix (G := G) C ι (a.map f) := by
  exact bijectiveStarTransport_apply (compactMatrixHom (𝕜 := 𝕜) (G := G) B ι)
    ⟨compactMatrix_injective B ι,compactMatrix_surjective B ι⟩ (matrixStarMap f) (compactMatrixHom (G := G) C ι) a

end CompactMap

end Bost.KK.ScalarIndex
