import Bost.TopK.Product

/-! # Effect of a continuous algebra homomorphism on the Bott product -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}

variable {A D : Type*} [NormedRing A] [NormedRing D] [NormedAlgebra 𝕜 A] [NormedAlgebra 𝕜 D]
    (f : A →A[𝕜] D)

abbrev onMatrix {ι : Type} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι A →+* Matrix ι ι D := f.toAlgHom.toRingHom.mapMatrix

def onProj (p : Proj A ι) : Proj D ι := ⟨onMatrix f p.val,by rw [← map_mul,p.property]⟩

omit [BottData 𝕜] in
theorem onProj_continuous : Continuous (onProj (ι:=ι) f) := by
  apply Continuous.subtype_mk
  exact continuous_matrix fun i j => f.continuous.comp (continuous_subtype_val.matrix_elem i j)

omit [BottData 𝕜] in
theorem onBlocks (x y z w : Matrix ι ι A) :
    onMatrix f (fromBlocks x y z w) =
      fromBlocks (onMatrix f x) (onMatrix f y) (onMatrix f z) (onMatrix f w) :=
  fromBlocks_map x y z w f

omit [BottData 𝕜] in
theorem onBase : onMatrix f (base ι A) = base ι D := by
  rw [base,onBlocks,map_one,map_zero]
  rfl

omit [BottData 𝕜] in
theorem onProj_ref : onProj f (reference A ι) = reference D ι := Subtype.ext (onBase f)

omit [BottData 𝕜] in
theorem onTurn (p : Matrix ι ι A) : onMatrix f (turn p) = turn (onMatrix f p) := by
  simp only [turn,upper,lower,map_mul,onBlocks,map_one,map_zero,map_neg]

omit [BottData 𝕜] in
theorem onDifference (p q : Matrix ι ι A) :
    onMatrix f (difference p q) = difference (onMatrix f p) (onMatrix f q) := by
  simp only [difference,map_mul,onTurn,onBlocks,map_zero,map_neg,map_sub,map_one]

omit [BottData 𝕜] in
theorem onSkron (p : Matrix ι ι A) (e : Matrix κ κ 𝕜) :
    onMatrix f (skron p e) = skron (onMatrix f p) e :=
  Matrix.ext fun _ _ => f.map_smul _ _

theorem onProduct (v : Euclid (B 𝕜)) (p : Proj A ι) :
    onMatrix f (product v p) = product v (onProj f p) := by
  rw [product,map_add,onSkron,onSkron,map_sub,map_one]
  rfl

theorem onBott (v : Euclid (B 𝕜)) (p : Proj A ι) :
    onProj f (bott v p) = bott v (onProj f p) := by
  apply Subtype.ext
  change onMatrix f (difference (product v p) (product v (reference A ι))) = _
  rw [onDifference,onProduct,onProduct,onProj_ref]
  rfl

end Bost.TopK
