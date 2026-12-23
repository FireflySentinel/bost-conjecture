module

public import Bost.Amenable.HigsonKasparovStageEmbedding
public import Bost.Amenable.HigsonKasparovDeformationStage
public import Bost.Amenable.HigsonKasparovContinuousField
public import Bost.Amenable.HigsonKasparovConjugation

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Metric
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField

local instance basicComplexOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder _
local instance basicComplexStarOrder : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing _

local instance basicAlgebraOrder (m : ℕ) : PartialOrder (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrder _
local instance basicAlgebraStarOrder (m : ℕ) : StarOrderedRing (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrderedRing _

local instance basicOperatorOrder (m : ℕ) : PartialOrder (Operators (RealVec m)) :=
  CStarAlgebra.spectralOrder _
local instance basicOperatorStarOrder (m : ℕ) : StarOrderedRing (Operators (RealVec m)) :=
  CStarAlgebra.spectralOrderedRing _

def closedKernel {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) : NonUnitalStarSubalgebra ℂ A where
  carrier := {x | φ x=0}
  zero_mem' := map_zero φ
  add_mem' hx hy := by
    rw [mem_ofPred_eq,map_add,hx,hy,add_zero]
  mul_mem' hx _ := by
    rw [mem_ofPred_eq,map_mul,hx,zero_mul]
  smul_mem' c _ hx := by
    rw [mem_ofPred_eq,map_smul,hx,smul_zero]
  star_mem' hx := by
    rw [mem_ofPred_eq,map_star,hx,star_zero]

instance isClosed_closedKernel {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) : IsClosed (closedKernel φ : Set A) :=
  isClosed_eq (OAI.WeakPureInfiniteness.nonUnitalStarHom_continuous φ) continuous_const

theorem norm_mapDeformationC0_of_injective {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) (hφ : Function.Injective φ) (s : C₀(ℝ,A)) :
    ‖Deformation.mapDeformationC0 (X:=ℝ) φ s‖=‖s‖ := by
  refine NonUnitalStarAlgHom.norm_map (Deformation.mapDeformationC0 (X:=ℝ) φ) (fun u v huv => ?_) s
  refine ZeroAtInftyContinuousMap.ext fun t => hφ ?_
  exact congrArg (fun f : C₀(ℝ,B) => f t) huv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H)

abbrev StageDeformation :=
  SuspendedMatrixDeformation (StageMatrixIndex (finiteAffineDim H P))
    (RealVec (finiteAffineDim H P))

def stageCore : NonUnitalStarSubalgebra ℂ (StageDeformation P) :=
  closedKernel (suspendedMatrixEvaluateAt (I:=StageMatrixIndex (finiteAffineDim H P))
    (E:=RealVec (finiteAffineDim H P)) endTime)

end Bost.Amenable.HigsonKasparov
