module

public import Bost.KK.RealTensor.Basic
public import Bost.KK.Existence.RealComplexification

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.KK.RealTensor

open Existence

universe u

variable {K A B : Type u}
  [NonUnitalNormedRing K] [StarRing K] [CStarRing K] [NormedSpace ℝ K] [StarModule ℝ K]
  [IsScalarTower ℝ K K] [SMulCommClass ℝ K K] [CompleteSpace K]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B] [StarModule ℝ B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B] [Fact (Statement.IsCStar ℝ B)]

def commutingLinear (f : K →ₗ[ℝ] B) (g : A →ₗ[ℝ] B) : K ⊗[ℝ] A →ₗ[ℝ] B :=
  TensorProduct.lift ((LinearMap.mul ℝ B).compl₁₂ f g)

theorem norm_commutingLinear_le (f : K →⋆ₙₐ[ℝ] B) (g : A →⋆ₙₐ[ℝ] B)
    (h : ∀ k a, f k * g a = g a * f k) (t : K ⊗[ℝ] A) :
    ‖commutingLinear (LinearMap.ofClass f) (LinearMap.ofClass g) t‖ ≤ ‖tens K A t‖ := by
  let R : RealForm B (Cx B) := RealComplexification.realForm
  let p : Pair K A :=
    { C := Cx B
      left := R.ι.comp f
      right := R.ι.comp g
      commute := fun k a => by
        change R.ι (f k) * R.ι (g a) = R.ι (g a) * R.ι (f k)
        rw [← map_mul, ← map_mul, h] }
  have he : R.ι (commutingLinear (LinearMap.ofClass f) (LinearMap.ofClass g) t) = p.eval t := by
    induction t with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul k a => exact map_mul R.ι (f k) (g a)
  have hn := norm_eval_le p t
  rw [← he] at hn
  exact (R.norm_ι _).symm.trans_le hn

end Bost.KK.RealTensor
