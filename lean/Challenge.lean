import Challenge.Assembly
import Challenge.Periodicity

/-!
# The Bost conjecture for discrete groups

Let `G` be a discrete group and `𝕜 = ℝ` or `ℂ`. The Bost assembly map
`K_j^G(E_fin G; 𝕜) → K_j(ℓ¹(G; 𝕜))` goes from the equivariant K-homology of the classifying space for
proper actions to the topological K-theory of the Banach algebra `ℓ¹(G; 𝕜)`. The conjecture says that it
is an isomorphism for every `G`, for both fields and in every integer degree `j`. This file states it.

The `Challenge` library imports only Mathlib. Its definitions have the same text as in the files of
`Bost/` named in the section headings.

* `Bost.Ell1 G 𝕜` is the Banach algebra `ℓ¹(G; 𝕜)` with convolution (`Challenge/L1Algebra.lean`).
* `Bost.TopK.K 𝕜 A j` is the topological K-group `K_j(A)` of a Banach algebra, the direct limit of the
  homotopy groups of the spaces of idempotent matrices over `A` along multiplication by the Bott class
  (`Challenge/KTheory.lean`). The Bott classes, of degree `2` over `ℂ` and `8` over `ℝ`, are in
  `Challenge/BottClass.lean`.
* `Bost.Telescope.Limit 𝕜 G X j` is the equivariant homology group `K_j^G(X; 𝕜)`, formed with the
  balanced smash product over the orbit category (`Challenge/OrbitCategory.lean`,
  `Challenge/Homology.lean`). The coefficients at an orbit are the idempotent matrices over its ℓ¹
  transport groupoid.
* `Bost.Proper.Simplex G` is the infinite simplex with vertex set `G`, and `Bost.Proper.Flag.Nerve G` is
  the geometric realization of the nerve of the poset of nonempty finite subsets of `G`
  (`Challenge/ProperSpace.lean`). Both are models of `E_fin G`.
* `Bost.TopK.evaluate 𝕜 G X j` is the homomorphism `K_j^G(X; 𝕜) → K_j(ℓ¹(G; 𝕜))` induced by the map from
  `X` to a point, and `Bost.TopK.assembly 𝕜 G j` is the case `X = Simplex G`.

The theorems are the following.

* `Bost.bost`: the Bost conjecture.
* `Bost.bost_on_nerve`: the same statement for the simplicial model of `E_fin G`.
* `Bost.Proper.Flag.contractible`, `Bost.Proper.Flag.empty`: the fixed points of a subgroup in this model
  are contractible if the subgroup is finite, and empty if it is infinite.
* `Bost.TopK.coset_coefficients`: the homology of an orbit `G/U` is `K_j(ℓ¹(U; 𝕜))`, and its map to
  `K_j(ℓ¹(G; 𝕜))` is induced by the inclusion of `ℓ¹(U; 𝕜)` in `ℓ¹(G; 𝕜)`.
* `Bost.complex_periodicity`, `Bost.real_periodicity`: the isomorphisms `K_j(A) ≅ K_{j+2}(A)` over `ℂ` and
  `K_j(A) ≅ K_{j+8}(A)` over `ℝ`, given by the product with the Bott class.
-/

noncomputable section
namespace Bost

/-- The Bost conjecture for discrete groups with real and complex coefficients. -/
theorem bost (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (TopK.assembly ℂ G j) ∧ Function.Bijective (TopK.assembly ℝ G j) := by
  sorry

/-- The direct limit over the geometric realization of the nerve of finite subsets. -/
theorem bost_on_nerve (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (TopK.evaluate ℂ G (Proper.Flag.Nerve G) j) ∧
    Function.Bijective (TopK.evaluate ℝ G (Proper.Flag.Nerve G) j) := by
  sorry

namespace Proper.Flag
variable {G : Type*} [Group G]

theorem contractible (U : Subgroup G) [Finite U] : ContractibleSpace (DL.Fixed (Nerve G) U) := by
  sorry

theorem empty (U : Subgroup G) [Infinite U] : IsEmpty (DL.Fixed (Nerve G) U) := by
  sorry

end Proper.Flag

namespace TopK
open Telescope OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}
variable {G : Type*} [Group G] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

/-- The homology of G/U is the K-theory of the ℓ¹ algebra of U, and evaluation on G/U is the
homomorphism induced by the inclusion of this algebra in that of G. -/
theorem coset_coefficients (U : Subgroup G) (j : ℤ) :
    ∃ e : Limit 𝕜 G (cosets U).T j ≃+ K 𝕜 (Ell1 U 𝕜) j,
      ∀ x, evaluate 𝕜 G (cosets U).T j x = map (inclusion 𝕜 U) j (e x) := by
  sorry

end TopK

open Spec Telescope
open TopK (axisSize ordered classAt Cubes K)
open Period (changeAxes)

/-- Complex Bott periodicity, in terms of representatives. -/
theorem complex_periodicity (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] (j : ℤ) :
    ∃ β : K ℂ A j ≃+ K ℂ A (j+2),
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ℕ)
        (h : axisSize ℂ j (a+2) = axisSize ℂ (j+2) (b+1)) (p : Cubes A ι (axis ℂ j (a+1))),
        β (classAt a p) = classAt b (changeAxes (ordered h) (TopK.Cubes.susp p)) := by
  sorry

/-- Real Bott periodicity, in terms of representatives. -/
theorem real_periodicity (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] (j : ℤ) :
    ∃ β : K ℝ A j ≃+ K ℝ A (j+8),
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ℕ)
        (h : axisSize ℝ j (a+2) = axisSize ℝ (j+8) (b+1)) (p : Cubes A ι (axis ℝ j (a+1))),
        β (classAt a p) = classAt b (changeAxes (ordered h) (TopK.Cubes.susp p)) := by
  sorry

end Bost
