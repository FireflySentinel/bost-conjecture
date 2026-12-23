module

public import Bost.Analytic.RelativeClutchIndex

@[expose] public section

noncomputable section
open Matrix Bost.TopK Bost.Spec WithLp

namespace Bost.Analytic

set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} {A : Type*} [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [NormedRing A] [NormedAlgebra 𝕜 A]
    (J : Ideal A) [J.IsTwoSided]

local notation "K𝑜" => idealAlgebra (𝕜 := 𝕜) J
local notation "U" => BanachUnitization 𝕜 K𝑜

def unitIdealIdempotentProjection (e : K𝑜) (he : e * e = e) : Proj U (Fin 1) := by
  let p : Matrix (Fin 1) (Fin 1) U := Matrix.diagonal fun _ => includeIdeal 𝕜 e
  have hp : p * p = p := by
    simp only [p, Matrix.diagonal_mul_diagonal, ← map_mul, he]
  exact ⟨fromBlocks 1 0 0 p, by simp [fromBlocks_multiply, hp]⟩

def idealIdempotentKZero (e : K𝑜) (he : e * e = e) :=
  normalizedProjectionKZero (scalarQuotient 𝕜 (I := K𝑜)) (unitIdealIdempotentProjection J e he)
    (by
      apply Subtype.ext
      apply Matrix.ext
      rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [unitIdealIdempotentProjection, onProj, onMatrix, reference, base]
      rfl)

theorem gradedFredholmCornerProjection_zero_positive_kZeroClass (e : A) (he : e * e = e) (heJ : e ∈ J) :
    let p : NormalizedIdealProjection J (base (Fin 2) 𝕜) :=
      gradedFredholmCornerProjection (𝕜 := 𝕜) J e 0 1 0 he (one_mul 1) (zero_mul 0)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simpa using J.neg_mem heJ)
    p.kZeroClass = idealIdempotentKZero J (⟨e, heJ⟩ : K𝑜) (Subtype.ext he) := by
  intro p
  let e' : K𝑜 := ⟨e, heJ⟩
  let s : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv.trans (Equiv.swap 0 1)
  have hs₀ : s.symm 0 = Sum.inr (0 : Fin 1) := by decide
  have hs₁ : s.symm 1 = Sum.inl (0 : Fin 1) := by decide
  have hmatrix := gradedFredholmCornerProjection_zero_positive (𝕜 := 𝕜) J e he heJ
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simpa using J.neg_mem heJ)
  have hp : relabel s (blockSum (unitIdealIdempotentProjection J e' (Subtype.ext he)) (reference U (Fin 1))) =
      p.toBanachProjection := by
    apply Subtype.ext
    show (relabel s (blockSum (unitIdealIdempotentProjection J e' (Subtype.ext he)) (reference U (Fin 1)))).val =
      (WithLp.unitizationAlgEquiv 𝕜).symm.toAlgHom.toRingHom.mapMatrix p.val
    rw [show p.val = _ from hmatrix]
    apply Matrix.ext
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [relabel, blockSum, unitIdealIdempotentProjection, Bost.Telescope.pair, interleave, reference, base,
        RingHom.mapMatrix_apply, hs₀, hs₁, includeIdeal, e']
    rfl
  symm
  unfold idealIdempotentKZero NormalizedIdealProjection.kZeroClass
  exact normalizedProjectionKZero_eq_of_expansion (scalarQuotient 𝕜 (I := K𝑜)) _ _ _ _ s hp

end Bost.Analytic
