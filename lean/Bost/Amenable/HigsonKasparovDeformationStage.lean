module

public import Bost.Amenable.HigsonKasparovDeformationSuspension
public import Bost.Amenable.HigsonKasparovDeformationMatrixC0
public import Bost.Amenable.HigsonKasparovDeformationSpinor
public import Bost.Amenable.HigsonKasparovBottMap
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public noncomputable section

open Filter Topology ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

local instance complexOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder _
local instance complexStarOrder : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing _
abbrev StageMatrixIndex (m : ℕ) := Finset (Fin m)

def spinOperatorEquiv (m : ℕ) : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ ≃⋆ₐ[ℂ] SpinOps m :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm.trans Matrix.toEuclideanCLM

def deformationPhaseCoordinates (m : ℕ) : (RealVec m × RealVec m) ≃ₜ (RealVec m × RealVec m) where
  toFun x := (x.2,(2*Real.pi)⁻¹ • x.1)
  invFun x := ((2*Real.pi) • x.2,x.1)
  left_inv x := by
    have h : (2*Real.pi:ℝ)≠0 := (mul_pos (by norm_num) Real.pi_pos).ne'
    change ((2*Real.pi) • ((2*Real.pi)⁻¹ • x.1),x.2)=x
    rw [smul_smul,mul_inv_cancel₀ h,one_smul]
  right_inv x := by
    have h : (2*Real.pi:ℝ)≠0 := (mul_pos (by norm_num) Real.pi_pos).ne'
    change (x.1,(2*Real.pi)⁻¹ • ((2*Real.pi) • x.2))=x
    rw [smul_smul,inv_mul_cancel₀ h,one_smul]
  continuous_toFun := continuous_snd.prodMk (continuous_fst.const_smul ((2*Real.pi)⁻¹ : ℝ))
  continuous_invFun := (continuous_snd.const_smul (2*Real.pi : ℝ)).prodMk continuous_fst

def deformationStageCoordinates (m : ℕ) : StageSpace m ≃ₜ StageSpace m :=
  (Homeomorph.refl ℝ).prodCongr (deformationPhaseCoordinates m)

local instance stageAlgebraOrder (m : ℕ) : PartialOrder (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrder _
local instance stageAlgebraStarOrder (m : ℕ) : StarOrderedRing (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrderedRing _

def deformationStageZero (m : ℕ) :=
  suspendedMatrixPoint (Y:=ℝ) (I:=StageMatrixIndex m) (evaluationZero (E:=RealVec m))
    (spinOperatorEquiv m).toNonUnitalStarAlgHom (deformationStageCoordinates m)

theorem deformationStageZero_surjective (m : ℕ) : Function.Surjective (deformationStageZero m) :=
  suspendedMatrixPoint_surjective _ _ _ evaluationZero_surjective (spinOperatorEquiv m).surjective

abbrev DeformationSpinor (m : ℕ) := Bost.KK.BottDirac.Amp (StageMatrixIndex m) (L2 (RealVec m))

local instance stageOperatorOrder (m : ℕ) : PartialOrder (Operators (RealVec m)) :=
  CStarAlgebra.spectralOrder _
local instance stageOperatorStarOrder (m : ℕ) : StarOrderedRing (Operators (RealVec m)) :=
  CStarAlgebra.spectralOrderedRing _

def deformationStagePositive (m : ℕ) (a : Time) :=
  suspendedMatrixOperator (Y:=ℝ) (I:=StageMatrixIndex m) (evaluationTime (E:=RealVec m) a)

theorem deformationStagePositive_compact (m : ℕ) (a : Time)
    (x : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m)) (t : ℝ) :
    IsCompactOperator (deformationStagePositive m a x t) :=
  suspendedMatrixOperator_compact (evaluationTime (E:=RealVec m) a)
    (fun y => deformation_compact y.property a) x t

end Bost.Amenable.HigsonKasparov.Deformation
