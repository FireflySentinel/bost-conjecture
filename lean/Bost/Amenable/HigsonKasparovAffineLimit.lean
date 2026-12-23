module

public import Bost.Amenable.HigsonKasparovAffineComposition
public import Bost.Amenable.HigsonKasparovLimitAction

@[expose] public noncomputable section

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def affineSystem (P Q : FiniteAffineStage H) (h : P ≤ Q) : finiteAffineAlg P →⋆ₙₐ[ℂ] finiteAffineAlg Q :=
  finiteAffineTransition h

theorem affineSystem_apply (P Q : FiniteAffineStage H) (h : P ≤ Q) (f : finiteAffineAlg P) :
    affineSystem H P Q h f = finiteAffineTransition h f := rfl

instance affineDirectedSystem : DirectedSystem (finiteAffineAlg (H:=H)) (fun i j h => affineSystem H i j h) where
  map_self i f := by
    rw [affineSystem_apply,finiteAffineTransition_refl]
  map_map {k j i} hij hjk f := by
    rw [affineSystem_apply,affineSystem_apply,affineSystem_apply,finiteAffineTransition_trans]

theorem norm_affineSystem (P Q : FiniteAffineStage H) (h : P ≤ Q) (f : finiteAffineAlg P) :
    ‖affineSystem H P Q h f‖ = ‖f‖ :=
  norm_finiteAffineTransition h f

instance affineSystemFact :
    Fact (∀ P Q (h : P ≤ Q) (f : finiteAffineAlg (H:=H) P), ‖affineSystem H P Q h f‖ = ‖f‖) where
  out := norm_affineSystem H

@[instance_reducible] def affineStageCStar (P : FiniteAffineStage H) : NonUnitalCStarAlgebra (finiteAffineAlg P) :=
  inferInstanceAs (NonUnitalCStarAlgebra (Stage (finiteAffineDim H P)))

def HilbertAlgebra := @IsometricLimit.CompleteCarrier (FiniteAffineStage H) inferInstance inferInstance inferInstance
  (finiteAffineAlg (H:=H)) (affineStageCStar H) (affineSystem H) (affineDirectedSystem H) (affineSystemFact H)

instance hilbertAlgebraCStar : NonUnitalCStarAlgebra (HilbertAlgebra H) :=
  @IsometricLimit.instNonUnitalCStarAlgebraCompleteCarrier (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (finiteAffineAlg (H:=H)) (affineStageCStar H) (affineSystem H) (affineDirectedSystem H) (affineSystemFact H)

def hilbertStageInclude (P : FiniteAffineStage H) : finiteAffineAlg P →⋆ₙₐ[ℂ] HilbertAlgebra H :=
  @IsometricLimit.completeStageInclude (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (finiteAffineAlg (H:=H)) (affineStageCStar H) (affineSystem H) (affineDirectedSystem H) (affineSystemFact H) P

theorem hilbertStageInclude_map (P Q : FiniteAffineStage H) (h : P ≤ Q) (f : finiteAffineAlg P) :
    hilbertStageInclude H Q (finiteAffineTransition h f) = hilbertStageInclude H P f :=
  @IsometricLimit.completeStageInclude_map (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (finiteAffineAlg (H:=H)) (affineStageCStar H) (affineSystem H) (affineDirectedSystem H) (affineSystemFact H) P Q h f

theorem dense_hilbertStageIncludes :
    Dense (⋃ P, Set.range (hilbertStageInclude H P) : Set (HilbertAlgebra H)) :=
  @IsometricLimit.dense_completeStageIncludes (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (finiteAffineAlg (H:=H)) (affineStageCStar H) (affineSystem H) (affineDirectedSystem H) (affineSystemFact H)

theorem norm_hilbertStageInclude (P : FiniteAffineStage H) (f : finiteAffineAlg P) :
    ‖hilbertStageInclude H P f‖ = ‖f‖ :=
  @IsometricLimit.norm_completeStageInclude (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (finiteAffineAlg (H:=H)) (affineStageCStar H) (affineSystem H) (affineDirectedSystem H) (affineSystemFact H) P f

variable {H} {G : Type*} [Group G] (A : AffineData H G)

def hilbertAlgebraAction : Bost.IsometricAction ℂ G (HilbertAlgebra H) :=
  letI : MulAction G (FiniteAffineStage H) := finiteAffineMulAction A
  @IsometricLimit.limitAction (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (finiteAffineAlg (H:=H)) (affineStageCStar H) (affineSystem H) (affineDirectedSystem H) (affineSystemFact H)
    G inferInstance (finiteAffineMulAction A) (finiteAffineMoveAlgEquiv A)
    (finiteAffineMove_mono A)
    (fun g _ _ h f => finiteAffineTransition_move A h g f)
    (fun P f => finiteAffineMoveAlgEquiv_one A P (one_smul G P) f)
    (fun g h P f => finiteAffineMoveAlgEquiv_mul A g h P (mul_smul g h P) f)

theorem hilbertAlgebraAction_stage (g : G) (P : FiniteAffineStage H) (f : finiteAffineAlg P) :
    hilbertAlgebraAction A g (hilbertStageInclude H P f) =
      hilbertStageInclude H (finiteAffineMove A g P) (finiteAffineMoveAlgEquiv A g P f) := by
  let _ : MulAction G (FiniteAffineStage H) := finiteAffineMulAction A
  exact @IsometricLimit.limitMove_include (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (finiteAffineAlg (H:=H)) (affineStageCStar H) (affineSystem H) (affineDirectedSystem H) (affineSystemFact H)
    G inferInstance (finiteAffineMulAction A) (finiteAffineMoveAlgEquiv A)
    (finiteAffineMove_mono A) (fun g _ _ h f => finiteAffineTransition_move A h g f) g P f

theorem hilbertAlgebraAction_preservesStar : (hilbertAlgebraAction A).PreservesStar := by
  constructor
  intro g x
  let _ : MulAction G (FiniteAffineStage H) := finiteAffineMulAction A
  let L := @IsometricLimit.limitMove (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (finiteAffineAlg (H:=H)) (affineStageCStar H) (affineSystem H) (affineDirectedSystem H) (affineSystemFact H)
    G inferInstance (finiteAffineMulAction A) (finiteAffineMoveAlgEquiv A)
    (finiteAffineMove_mono A) (fun g _ _ h f => finiteAffineTransition_move A h g f) g
  exact map_star L x

end Bost.Amenable.HigsonKasparov
