module

public import Bost.Amenable.HigsonKasparovAffineCenter
public import Bost.Amenable.HigsonKasparovAffineFunctor

@[expose] public noncomputable section

open Set Topology Filter
open scoped ZeroAtInfty InnerProductSpace CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def affineCenterPullHom (i : V →ₗᵢ[ℝ] H) (a : H) : C₀(Center V,ℂ) →⋆ₙₐ[ℂ] C₀(Center H,ℂ) :=
  let p : CocompactMap (Center H) (Center V) :=
    ⟨⟨affineCenterProjection i a,(proper_affineCenterProjection i a).continuous⟩,
      (isProperMap_iff_tendsto_cocompact.mp (proper_affineCenterProjection i a)).2⟩
  {ZeroAtInftyContinuousMap.compNonUnitalAlgHom p with map_star' _ := rfl}

theorem affineCenterPullHom_apply (i : V →ₗᵢ[ℝ] H) (a : H) (f : C₀(Center V,ℂ)) (z : Center H) :
    affineCenterPullHom i a f z = f (affineCenterProjection i a z) := rfl

theorem affineCenterProjection_zero (i : V →ₗᵢ[ℝ] H) (z : Center H) :
    affineCenterProjection i 0 z = centerProjection i z := by
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · apply WeakDual.toStrongDual.injective
      ext x
      exact affineCenterProjection_first i 0 z x
    · apply WeakDual.toStrongDual.injective
      ext x
      change (affineCenterProjection i 0 z).val.1.2 x = _
      rw [affineCenterProjection_second,inner_zero_left,sub_zero]
      rfl
  · change height V (affineCenterProjection i 0 z) = _
    rw [affineCenterProjection_height,map_zero,norm_zero,mul_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
    rfl

variable {m n : ℕ}

theorem stageCenterPoint_inverseAffine (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) (x : StageSpace m) :
    stageCenterPoint ((stageAffineHomeo u b).symm x) =
      affineCenterProjection u.toLinearIsometry b (stageCenterPoint x) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · apply WeakDual.toStrongDual.injective
      ext y
      change ⟪u.symm x.2.1,y⟫_ℝ = (affineCenterProjection u.toLinearIsometry b (stageCenterPoint x)).val.1.1 y
      rw [affineCenterProjection_first]
      change ⟪u.symm x.2.1,y⟫_ℝ = ⟪x.2.1,u y⟫_ℝ
      rw [← u.inner_map_map,u.apply_symm_apply]
    · apply WeakDual.toStrongDual.injective
      ext y
      change ⟪u.symm (x.2.2-b),y⟫_ℝ = (affineCenterProjection u.toLinearIsometry b (stageCenterPoint x)).val.1.2 y
      rw [affineCenterProjection_second]
      change ⟪u.symm (x.2.2-b),y⟫_ℝ = ⟪x.2.2,u y⟫_ℝ - ⟪b,u y⟫_ℝ
      rw [← u.inner_map_map,u.apply_symm_apply,inner_sub_left]
  · change (bottRadius ((stageAffineHomeo u b).symm x))^2 =
      height (RealVec m) (affineCenterProjection u.toLinearIsometry b (stageCenterPoint x))
    rw [affineCenterProjection_height,bottRadius_sq,stageCenterPoint_height,bottRadius_sq]
    change x.1^2 + ‖u.symm x.2.1‖^2 + ‖u.symm (x.2.2-b)‖^2 =
      x.1^2 + ‖x.2.1‖^2+‖x.2.2‖^2 - 2*⟪x.2.2,b⟫_ℝ+‖b‖^2
    rw [u.symm.norm_map,u.symm.norm_map,norm_sub_sq_real]
    ring

theorem stageAffineFunction_center (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m)
    (f : C₀(Center (RealVec m),ℂ)) :
    stageAffineFunction u b (stageCenterFunction f) = stageCenterFunction (affineCenterPullHom u.toLinearIsometry b f) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change stageFiberAction u (stageCenterFunction f ((stageAffineHomeo u b).symm x)) = _
  rw [stageCenterFunction_apply,stageCenterFunction_apply,stageCenterPoint_inverseAffine,affineCenterPullHom_apply]
  exact (stageFiberAction u).toStarAlgHom.commutes _

theorem stageOfAffineIso_center (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n) (f : C₀(Center (RealVec m),ℂ)) :
    stageOfAffineIso e (stageCenterFunction f) =
      stageCenterFunction (affineCenterPullHom e.linearIsometryEquiv.toLinearIsometry (e 0) f) := by
  have h := dim_eq_of_affineIso e
  subst n
  rw [stageOfAffineIso_same,stageAffineFunction_center]

end Bost.Amenable.HigsonKasparov
