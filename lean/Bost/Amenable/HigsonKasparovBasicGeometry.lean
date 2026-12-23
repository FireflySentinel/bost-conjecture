module

public import Bost.Amenable.HigsonKasparovBasicLimit
public import Bost.Amenable.HigsonKasparovAffineCovariance

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open FockSpace TensorHilbert Deformation

attribute [local irreducible] finiteAffineDim finiteAffineComplementDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem stageSplitting_symm_toLp [CompleteSpace H] (P : FiniteAffineStage H)
    (u : P.val.directionᗮ) (x : RealVec (finiteAffineDim H P)) :
    (stageSplitting P).symm (WithLp.toLp 2 (u,x))=
      (u:H)+(finiteAffineLinearChart H P x : H) :=
  add_comm (finiteAffineLinearChart H P x : H) (u:H)

theorem adaptedCoordinates_chart (P Q : FiniteAffineStage H) (hPQ : P ≤ Q)
    (w : RealVec (finiteAffineDim H P+finiteAffineComplementDim H P Q)) :
    (finiteAffineLinearChart H Q (adaptedToStandardCoordinates P Q hPQ w) : H)+
        (finiteAffineOrigin H Q : H)=
      (finiteAffineAdaptedLinear H P Q hPQ w : H)+(finiteAffineOrigin H P : H) := by
  have h : finiteAffineChart H Q (adaptedToStandardCoordinates P Q hPQ w)=
      finiteAffineAdaptedChart H P Q hPQ w :=
    (finiteAffineChart H Q).apply_symm_apply _
  exact congrArg Subtype.val h

theorem adaptedCoordinates_shift (P Q : FiniteAffineStage H) (hPQ : P ≤ Q) :
    (finiteAffineLinearChart H Q (adaptedToStandardCoordinates P Q hPQ 0) : H)+
        (finiteAffineOrigin H Q : H)=(finiteAffineOrigin H P : H) := by
  rw [adaptedCoordinates_chart,map_zero,ZeroMemClass.coe_zero,zero_add]

theorem adaptedCoordinates_linear (P Q : FiniteAffineStage H) (hPQ : P ≤ Q)
    (w : RealVec (finiteAffineDim H P+finiteAffineComplementDim H P Q)) :
    (finiteAffineLinearChart H Q
        ((adaptedToStandardCoordinates P Q hPQ).linearIsometryEquiv w) : H)=
      (finiteAffineAdaptedLinear H P Q hPQ w : H) := by
  have h₁ : adaptedToStandardCoordinates P Q hPQ w=
      (adaptedToStandardCoordinates P Q hPQ).linearIsometryEquiv w+
        adaptedToStandardCoordinates P Q hPQ 0 := by
    have h := (adaptedToStandardCoordinates P Q hPQ).map_vadd 0 w
    simpa only [vadd_eq_add,add_zero] using h
  have h₂ := adaptedCoordinates_chart P Q hPQ w
  rw [h₁,map_add,Submodule.coe_add,add_assoc,adaptedCoordinates_shift] at h₂
  exact add_right_cancel h₂

def complementCoordinates (P Q : FiniteAffineStage H) :
    RealVec (finiteAffineComplementDim H P Q) ≃ₗᵢ[ℝ]
      ↥(P.val.directionᗮ ⊓ Q.val.direction) :=
  (finiteAffineComplementChart H P Q).trans
    (LinearIsometryEquiv.ofEq (finiteAffineComplement H P Q)
      (P.val.directionᗮ ⊓ Q.val.direction) (inf_comm _ _))

def blockCoordinates (P Q : FiniteAffineStage H) (hPQ : P ≤ Q) :
    WithLp 2 (RealVec (finiteAffineDim H P) × RealVec (finiteAffineComplementDim H P Q)) ≃ₗᵢ[ℝ]
      RealVec (finiteAffineDim H Q) :=
  (realSplitting (finiteAffineDim H P) (finiteAffineComplementDim H P Q)).symm.trans
    (adaptedToStandardCoordinates P Q hPQ).linearIsometryEquiv

theorem complement_le_domain [CompleteSpace H] (h : CompactWeight H) (P Q : FiniteAffineStage H)
    (hQ : (Q.val : Set H) ⊆ h.domain) : P.val.directionᗮ ⊓ Q.val.direction ≤ h.domain := by
  intro x hx
  have ho := hQ (finiteAffineOrigin H Q).property
  have hx' := hQ (AffineSubspace.vadd_mem_of_mem_direction hx.2 (finiteAffineOrigin H Q).property)
  have hd := h.domain.sub_mem hx' ho
  rwa [vadd_eq_add,add_sub_cancel_right] at hd

theorem stageShift_block [CompleteSpace H] (P Q : FiniteAffineStage H) (hPQ : P ≤ Q)
    (a : Ioi (0:ℝ)) :
    (stageSplitting Q).symm (WithLp.toLp 2
        (0,(Real.sqrt a.val)⁻¹ • adaptedToStandardCoordinates P Q hPQ 0))+stageShift Q a=
      stageShift P a := by
  rw [stageSplitting_symm_toLp,ZeroMemClass.coe_zero,zero_add]
  change (finiteAffineLinearChart H Q
      ((Real.sqrt a.val)⁻¹ • adaptedToStandardCoordinates P Q hPQ 0) : H)+
    (Real.sqrt a.val)⁻¹ • (finiteAffineOrigin H Q : H)=
    (Real.sqrt a.val)⁻¹ • (finiteAffineOrigin H P : H)
  rw [map_smul,Submodule.coe_smul,← smul_add,adaptedCoordinates_shift]

theorem stageSplitting_block [CompleteSpace H] (P Q : FiniteAffineStage H) (hPQ : P ≤ Q)
    (hVW : P.val.direction ≤ Q.val.direction) (u : Q.val.directionᗮ)
    (v : RealVec (finiteAffineDim H P)) (d : RealVec (finiteAffineComplementDim H P Q)) :
    (stageSplitting Q).symm (WithLp.toLp 2 (u,blockCoordinates P Q hPQ (WithLp.toLp 2 (v,d))))=
      (stageSplitting P).symm (WithLp.toLp 2 (CompactWeight.sumSplitting P.val.direction
        Q.val.direction hVW (complementCoordinates P Q) (WithLp.toLp 2 (u,d)),v)) := by
  rw [stageSplitting_symm_toLp,stageSplitting_symm_toLp,CompactWeight.coe_sumSplitting]
  have h₁ : realSplit ((realSplitting (finiteAffineDim H P)
      (finiteAffineComplementDim H P Q)).symm (WithLp.toLp 2 (v,d)))=(v,d) :=
    congrArg WithLp.ofLp ((realSplitting (finiteAffineDim H P)
      (finiteAffineComplementDim H P Q)).apply_symm_apply (WithLp.toLp 2 (v,d)))
  have h₂ : (finiteAffineLinearChart H Q
        (blockCoordinates P Q hPQ (WithLp.toLp 2 (v,d))) : H)=
      (finiteAffineLinearChart H P v : H)+(finiteAffineComplementChart H P Q d : H) := by
    change (finiteAffineLinearChart H Q
      ((adaptedToStandardCoordinates P Q hPQ).linearIsometryEquiv
        ((realSplitting (finiteAffineDim H P) (finiteAffineComplementDim H P Q)).symm
          (WithLp.toLp 2 (v,d)))) : H)=_
    rw [adaptedCoordinates_linear,finiteAffineAdaptedLinear_apply,h₁]
  rw [h₂]
  change (u:H)+((finiteAffineLinearChart H P v : H)+(finiteAffineComplementChart H P Q d : H))=
    (u:H)+(finiteAffineComplementChart H P Q d : H)+(finiteAffineLinearChart H P v : H)
  abel

end Bost.Amenable.HigsonKasparov
