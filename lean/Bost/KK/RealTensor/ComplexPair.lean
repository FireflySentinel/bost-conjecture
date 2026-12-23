module

public import Bost.KK.RealTensor.Basic

@[expose] public noncomputable section

namespace Bost.KK.RealTensor

universe u

variable {K A : Type u}
  [NonUnitalNormedRing K] [StarRing K] [CStarRing K] [NormedSpace ℝ K] [StarModule ℝ K]
  [IsScalarTower ℝ K K] [SMulCommClass ℝ K K] [CompleteSpace K]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  {E C : Type u} [NonUnitalCStarAlgebra E] [CStarAlgebra C]

theorem norm_le_complexPair (n : K →ₗ[ℝ] ℂ) (hm : ∀ k l, n (k * l) = n k * n l)
    (hs : ∀ k, n (star k) = star (n k)) (ι : A →⋆ₙₐ[ℝ] E) (φ : E →⋆ₙₐ[ℂ] C)
    (hφ : ∀ e, ‖φ e‖ = ‖e‖) (k₁ k₂ : K) (a₁ a₂ : A) (w : E)
    (hw : algebraMap ℂ C (n k₁) * φ (ι a₁) + algebraMap ℂ C (n k₂) * φ (ι a₂) = φ w) :
    ‖w‖ ≤ ‖tmul k₁ a₁ + tmul k₂ a₂‖ := by
  let p : Pair K A :=
    { C := C
      left :=
        { toFun := fun k => algebraMap ℂ C (n k)
          map_smul' := fun r k => by
            refine (congrArg (algebraMap ℂ C) ((map_smul n r k).trans
              (Complex.coe_smul r (n k)).symm)).trans ?_
            exact ((Algebra.linearMap ℂ C).map_smul (r : ℂ) (n k)).trans (Complex.coe_smul r _)
          map_zero' := by rw [map_zero, map_zero]
          map_add' := fun a b => by rw [map_add, map_add]
          map_mul' := fun a b => by rw [hm, map_mul]
          map_star' := fun a => by rw [hs, algebraMap_star_comm] }
      right :=
        { toFun := fun a => φ (ι a)
          map_smul' := fun r a => by
            refine (congrArg φ ((map_smul ι r a).trans (Complex.coe_smul r (ι a)).symm)).trans ?_
            exact (map_smul φ (r : ℂ) (ι a)).trans (Complex.coe_smul r _)
          map_zero' := by rw [map_zero, map_zero]
          map_add' := fun a b => by rw [map_add, map_add]
          map_mul' := fun a b => by rw [map_mul, map_mul]
          map_star' := fun a => by rw [map_star, map_star] }
      commute := fun k a => Algebra.commutes (n k) (φ (ι a)) }
  have h := norm_eval_le p (TensorProduct.tmul ℝ k₁ a₁ + TensorProduct.tmul ℝ k₂ a₂)
  have h₁ : p.eval (TensorProduct.tmul ℝ k₁ a₁ + TensorProduct.tmul ℝ k₂ a₂) = φ w := by
    rw [map_add, Pair.eval_tmul, Pair.eval_tmul]
    exact hw
  have h₂ : tens K A (TensorProduct.tmul ℝ k₁ a₁ + TensorProduct.tmul ℝ k₂ a₂) =
      tmul k₁ a₁ + tmul k₂ a₂ := map_add _ _ _
  rw [h₁, h₂] at h
  exact (hφ w).symm.trans_le h

end Bost.KK.RealTensor
