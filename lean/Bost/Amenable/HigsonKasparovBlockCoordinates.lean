module

public import Bost.Amenable.HigsonKasparovCenterTransition
public import Bost.Amenable.HigsonKasparovRealCoordinates

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {m n : ℕ}

def realSplitLinearEquiv (m n : ℕ) : RealVec (m+n) ≃ₗ[ℝ] RealVec m × RealVec n where
  toFun := realSplit
  invFun := realJoin
  left_inv := realJoin_realSplit
  right_inv := realSplit_realJoin
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def realBlock (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n) :
    RealVec (m+n) ≃ₗᵢ[ℝ] RealVec (m+n) where
  toLinearEquiv := ((realSplitLinearEquiv m n).trans (u.toLinearEquiv.prodCongr v.toLinearEquiv)).trans
    (realSplitLinearEquiv m n).symm
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖realJoin (u (realSplit x).1,v (realSplit x).2)‖^2 = ‖x‖^2
    rw [norm_sq_realSplit (m:=m) (n:=n) (realJoin (u (realSplit x).1,v (realSplit x).2)),
      realSplit_realJoin,u.norm_map,v.norm_map,norm_sq_realSplit (m:=m) (n:=n) x]

theorem realBlock_apply (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n) (x : RealVec (m+n)) :
    realBlock u v x = realJoin (u (realSplit x).1,v (realSplit x).2) := rfl

theorem realSplit_realBlock (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n) (x : RealVec (m+n)) :
    realSplit (realBlock u v x) = (u (realSplit x).1,v (realSplit x).2) := by
  rw [realBlock_apply,realSplit_realJoin]

theorem realBlock_symm (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n) :
    (realBlock u v).symm = realBlock u.symm v.symm := rfl

theorem realBlock_mul (u₁ u₂ : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v₁ v₂ : RealVec n ≃ₗᵢ[ℝ] RealVec n) :
    realBlock (u₁*u₂) (v₁*v₂) = realBlock u₁ v₁ * realBlock u₂ v₂ := by
  apply LinearIsometryEquiv.ext
  intro x
  change realBlock (u₁*u₂) (v₁*v₂) x = realBlock u₁ v₁ (realBlock u₂ v₂ x)
  rw [realBlock_apply,realBlock_apply u₁ v₁,realSplit_realBlock]
  rfl

theorem realBlock_leftCoordinateIncl (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n)
    (x : RealVec m) : realBlock u v (leftCoordinateIncl m n x) = leftCoordinateIncl m n (u x) := by
  change realBlock u v (realJoin (x,0)) = realJoin (u x,0)
  rw [realBlock_apply,realSplit_realJoin,map_zero]

end Bost.Amenable.HigsonKasparov
