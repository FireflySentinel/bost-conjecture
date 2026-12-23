module

public import Bost.Amenable.HigsonKasparovAffineStage
public import Bost.Amenable.HigsonKasparovCenterTransition

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (P Q : FiniteAffineStage H)

def finiteAffineAdaptedLinear (h : P ≤ Q) :
    RealVec (finiteAffineDim H P + finiteAffineComplementDim H P Q) →ₗ[ℝ] Q.val.direction where
  toFun x := ⟨(finiteAffineLinearChart H P (realSplit x).1 : H) +
      (finiteAffineComplementChart H P Q (realSplit x).2 : H),
    Q.val.direction.add_mem (AffineSubspace.direction_le h (finiteAffineLinearChart H P (realSplit x).1).property)
      (finiteAffineComplementChart H P Q (realSplit x).2).property.1⟩
  map_add' x y := by
    apply Subtype.ext
    change (finiteAffineLinearChart H P ((realSplit x).1 + (realSplit y).1) : H) +
      (finiteAffineComplementChart H P Q ((realSplit x).2 + (realSplit y).2) : H) =
      ((finiteAffineLinearChart H P (realSplit x).1 : H) + (finiteAffineComplementChart H P Q (realSplit x).2 : H)) +
      ((finiteAffineLinearChart H P (realSplit y).1 : H) + (finiteAffineComplementChart H P Q (realSplit y).2 : H))
    rw [map_add,map_add,Submodule.coe_add,Submodule.coe_add]
    abel
  map_smul' r x := by
    apply Subtype.ext
    change (finiteAffineLinearChart H P (r • (realSplit x).1) : H) +
      (finiteAffineComplementChart H P Q (r • (realSplit x).2) : H) =
      r • ((finiteAffineLinearChart H P (realSplit x).1 : H) + (finiteAffineComplementChart H P Q (realSplit x).2 : H))
    rw [map_smul,map_smul,Submodule.coe_smul,Submodule.coe_smul,smul_add]

theorem finiteAffineAdaptedLinear_apply (h : P ≤ Q)
    (x : RealVec (finiteAffineDim H P + finiteAffineComplementDim H P Q)) :
    (finiteAffineAdaptedLinear H P Q h x : H) =
      (finiteAffineLinearChart H P (realSplit x).1 : H) +
      (finiteAffineComplementChart H P Q (realSplit x).2 : H) := rfl

def finiteAffineAdaptedIsometry (h : P ≤ Q) :
    RealVec (finiteAffineDim H P + finiteAffineComplementDim H P Q) →ₗᵢ[ℝ] Q.val.direction where
  __ := finiteAffineAdaptedLinear H P Q h
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(finiteAffineAdaptedLinear H P Q h x : H)‖^2 = _
    rw [finiteAffineAdaptedLinear_apply,norm_sq_realSplit]
    calc
      _ = ‖(finiteAffineLinearChart H P (realSplit x).1 : H)‖^2 +
          ‖(finiteAffineComplementChart H P Q (realSplit x).2 : H)‖^2 := by
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real
          (finiteAffineComplement_orthogonality H P Q (finiteAffineLinearChart H P (realSplit x).1)
            (finiteAffineComplementChart H P Q (realSplit x).2))
      _ = _ := congrArg₂ (fun a b : ℝ => a^2+b^2)
        ((finiteAffineLinearChart H P).norm_map _) ((finiteAffineComplementChart H P Q).norm_map _)

theorem finiteAffineAdaptedIsometry_surjective (h : P ≤ Q) :
    Function.Surjective (finiteAffineAdaptedIsometry H P Q h) := by
  intro x
  let a : P.val.direction := P.val.direction.orthogonalProjectionOnto (x : H)
  let b : finiteAffineComplement H P Q := ⟨(x : H) - (a : H),
    ⟨Q.val.direction.sub_mem x.property (AffineSubspace.direction_le h a.property),
      P.val.direction.sub_starProjection_mem_orthogonal (x : H)⟩⟩
  let u := (finiteAffineLinearChart H P).symm a
  let v := (finiteAffineComplementChart H P Q).symm b
  refine ⟨realJoin (u,v),Subtype.ext ?_⟩
  change (finiteAffineAdaptedLinear H P Q h (realJoin (u,v)) : H) = _
  rw [finiteAffineAdaptedLinear_apply,realSplit_realJoin]
  change ((finiteAffineLinearChart H P) ((finiteAffineLinearChart H P).symm a) : H) +
    ((finiteAffineComplementChart H P Q) ((finiteAffineComplementChart H P Q).symm b) : H) = (x : H)
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  change (a : H) + ((x : H) - (a : H)) = (x : H)
  abel

def finiteAffineAdaptedLinearChart (h : P ≤ Q) :
    RealVec (finiteAffineDim H P + finiteAffineComplementDim H P Q) ≃ₗᵢ[ℝ] Q.val.direction :=
  LinearIsometryEquiv.ofSurjective (finiteAffineAdaptedIsometry H P Q h)
    (finiteAffineAdaptedIsometry_surjective H P Q h)

theorem finiteAffineDim_add_complement (h : P ≤ Q) :
    finiteAffineDim H P + finiteAffineComplementDim H P Q = finiteAffineDim H Q := by
  calc
    _ = Module.finrank ℝ (RealVec (finiteAffineDim H P + finiteAffineComplementDim H P Q)) :=
      (finrank_euclideanSpace_fin (𝕜:=ℝ)).symm
    _ = _ := (finiteAffineAdaptedLinearChart H P Q h).toLinearEquiv.finrank_eq

def finiteAffineAdaptedChart (h : P ≤ Q) :
    RealVec (finiteAffineDim H P + finiteAffineComplementDim H P Q) ≃ᵃⁱ[ℝ] Q.val :=
  (finiteAffineAdaptedLinearChart H P Q h).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ ⟨(finiteAffineOrigin H P : H),h (finiteAffineOrigin H P).property⟩)

theorem finiteAffineAdaptedChart_left (h : P ≤ Q) (x : RealVec (finiteAffineDim H P)) :
    (finiteAffineAdaptedChart H P Q h (leftCoordinateIncl _ _ x) : H) = finiteAffineChart H P x := by
  change (finiteAffineAdaptedLinear H P Q h (realJoin (x,0)) : H) + (finiteAffineOrigin H P : H) = _
  rw [finiteAffineAdaptedLinear_apply,realSplit_realJoin,finiteAffineChart_apply]
  simp

end Bost.Amenable.HigsonKasparov
