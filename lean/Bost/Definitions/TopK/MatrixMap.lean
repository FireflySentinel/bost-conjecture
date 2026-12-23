module

public import Definitions.TopK.Product

@[expose] public section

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

def onProjMap : {g : C(Proj A ι, Proj D ι) //
    g (reference A ι) = reference D ι ∧
      ∀ (v : Euclid (B 𝕜)) (p : Proj A ι), onProj f (bott v p) = bott v (g p)} := by
  have onProj_continuous : Continuous (onProj (ι:=ι) f) := by
    apply Continuous.subtype_mk
    exact continuous_matrix fun i j => f.continuous.comp (continuous_subtype_val.matrix_elem i j)

  have onBlocks {ι : Type} [Fintype ι] [DecidableEq ι] (x y z w : Matrix ι ι A) :
      onMatrix f (fromBlocks x y z w) =
        fromBlocks (onMatrix f x) (onMatrix f y) (onMatrix f z) (onMatrix f w) :=
    fromBlocks_map x y z w f

  have onBase {ι : Type} [Fintype ι] [DecidableEq ι] : onMatrix f (base ι A) = base ι D := by
    rw [base,onBlocks,map_one,map_zero]
    rfl

  have onProj_ref {ι : Type} [Fintype ι] [DecidableEq ι] : onProj f (reference A ι) = reference D ι := Subtype.ext (onBase (ι := ι))

  have onTurn {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι A) : onMatrix f (turn p) = turn (onMatrix f p) := by
    simp only [turn,upper,lower,map_mul,onBlocks,map_one,map_zero,map_neg]

  have onDifference {ι : Type} [Fintype ι] [DecidableEq ι] (p q : Matrix ι ι A) :
      onMatrix f (difference p q) = difference (onMatrix f p) (onMatrix f q) := by
    simp only [difference,map_mul,onTurn,onBlocks,map_zero,map_neg,map_sub,map_one]

  have onSkron {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ] (p : Matrix ι ι A) (e : Matrix κ κ 𝕜) :
      onMatrix f (skron p e) = skron (onMatrix f p) e :=
    Matrix.ext fun _ _ => f.map_smul _ _

  have onProduct {ι : Type} [Fintype ι] [DecidableEq ι] (v : Euclid (B 𝕜)) (p : Proj A ι) :
      onMatrix f (product v p) = product v (onProj f p) := by
    rw [product,map_add,onSkron,onSkron,map_sub,map_one]
    rfl

  have onBott (v : Euclid (B 𝕜)) (p : Proj A ι) :
      onProj f (bott v p) = bott v (onProj f p) := by
    apply Subtype.ext
    change onMatrix f (difference (product v p) (product v (reference A ι))) = _
    rw [onDifference,onProduct,onProduct,onProj_ref]
    rfl

  exact ⟨⟨onProj f, onProj_continuous⟩, onProj_ref, onBott⟩

end Bost.TopK
