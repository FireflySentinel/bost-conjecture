module

public import Bost.Amenable.HigsonKasparovAffineCenterDensity
public import Bost.Amenable.HigsonKasparovAffineLimit

@[expose] public noncomputable section

open Set Topology
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

instance affineCenterDirectedSystem : DirectedSystem (FiniteCenterStage H) (fun P Q h => affineCenterSystem H P Q h) where
  map_self P f := (finiteAffineCenterHom_injective H P) (finiteAffineCenterHom_compatible H P P le_rfl f)
  map_map {R Q P} hp hq f := by
    apply finiteAffineCenterHom_injective H R
    rw [finiteAffineCenterHom_compatible,finiteAffineCenterHom_compatible,finiteAffineCenterHom_compatible]

instance affineCenterSystemFact :
    Fact (∀ P Q (h : P ≤ Q) (f : FiniteCenterStage H P), ‖affineCenterSystem H P Q h f‖ = ‖f‖) where
  out := norm_affineCenterSystem H

@[instance_reducible] def finiteCenterCStar (P : FiniteAffineStage H) :
    NonUnitalCStarAlgebra (FiniteCenterStage H P) := inferInstanceAs (NonUnitalCStarAlgebra C₀(Center (RealVec (finiteAffineDim H P)),ℂ))

def CompleteCenter := @IsometricLimit.CompleteCarrier (FiniteAffineStage H) inferInstance inferInstance inferInstance
  (FiniteCenterStage H) (finiteCenterCStar H) (affineCenterSystem H) (affineCenterDirectedSystem H) (affineCenterSystemFact H)

instance completeCenterCStar : NonUnitalCStarAlgebra (CompleteCenter H) :=
  @IsometricLimit.instNonUnitalCStarAlgebraCompleteCarrier (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (FiniteCenterStage H) (finiteCenterCStar H) (affineCenterSystem H) (affineCenterDirectedSystem H) (affineCenterSystemFact H)

def completeCenterStageInclude (P : FiniteAffineStage H) : FiniteCenterStage H P →⋆ₙₐ[ℂ] CompleteCenter H :=
  @IsometricLimit.completeStageInclude (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (FiniteCenterStage H) (finiteCenterCStar H) (affineCenterSystem H) (affineCenterDirectedSystem H) (affineCenterSystemFact H) P

theorem dense_completeCenterStageIncludes :
    Dense (⋃ P, Set.range (completeCenterStageInclude H P) : Set (CompleteCenter H)) :=
  @IsometricLimit.dense_completeStageIncludes (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (FiniteCenterStage H) (finiteCenterCStar H) (affineCenterSystem H) (affineCenterDirectedSystem H) (affineCenterSystemFact H)

def completeCenterHom : CompleteCenter H →⋆ₙₐ[ℂ] C₀(Center H,ℂ) :=
  @IsometricLimit.completeStageLift (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (FiniteCenterStage H) (finiteCenterCStar H) (affineCenterSystem H) (affineCenterDirectedSystem H) (affineCenterSystemFact H)
    C₀(Center H,ℂ) inferInstance (finiteAffineCenterHom H) (finiteAffineCenterHom_compatible H)

theorem completeCenterHom_stage (P : FiniteAffineStage H) (f : FiniteCenterStage H P) :
    completeCenterHom H (completeCenterStageInclude H P f) = finiteAffineCenterHom H P f :=
  @IsometricLimit.completeStageLift_include (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (FiniteCenterStage H) (finiteCenterCStar H) (affineCenterSystem H) (affineCenterDirectedSystem H) (affineCenterSystemFact H)
    C₀(Center H,ℂ) inferInstance (finiteAffineCenterHom H) (finiteAffineCenterHom_compatible H) P f

theorem norm_completeCenterStageInclude (P : FiniteAffineStage H) (f : FiniteCenterStage H P) :
    ‖completeCenterStageInclude H P f‖ = ‖f‖ :=
  @IsometricLimit.norm_completeStageInclude (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (FiniteCenterStage H) (finiteCenterCStar H) (affineCenterSystem H) (affineCenterDirectedSystem H) (affineCenterSystemFact H) P f

theorem completeCenterHom_isometry : Isometry (completeCenterHom H) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  have hF : Continuous (completeCenterHom H) :=
    AlgebraCompletion.continuous_of_contracting (A:=CompleteCenter H) (B:=C₀(Center H,ℂ)) _
      (NonUnitalStarAlgHom.norm_apply_le (A:=CompleteCenter H) (B:=C₀(Center H,ℂ)) _)
  have hc : IsClosed {z : CompleteCenter H | ‖completeCenterHom H z‖ = ‖z‖} :=
    isClosed_eq hF.norm continuous_norm
  apply hc.closure_subset_iff.mpr _ ((dense_completeCenterStageIncludes H) x)
  intro z hz
  obtain ⟨P,f,rfl⟩ := mem_iUnion.mp hz
  change ‖completeCenterHom H (completeCenterStageInclude H P f)‖ = ‖completeCenterStageInclude H P f‖
  rw [completeCenterHom_stage,norm_completeCenterStageInclude,norm_finiteAffineCenterHom]

theorem completeCenterHom_surjective : Function.Surjective (completeCenterHom H) := by
  have hr : (affineCenterAlgebra H : Set C₀(Center H,ℂ)) ⊆ range (completeCenterHom H) := by
    rw [affineCenterAlgebra,NonUnitalStarSubalgebra.coe_iSup_of_directed (affineCenterAlgebra_directed H)]
    intro z hz
    obtain ⟨P,hP⟩ := mem_iUnion.mp hz
    obtain ⟨f,rfl⟩ := (finiteAffineCenterHom H P).mem_range.mp hP
    exact ⟨completeCenterStageInclude H P f,completeCenterHom_stage H P f⟩
  have h := closure_minimal hr (completeCenterHom_isometry H).isClosedEmbedding.isClosed_range
  rw [(dense_affineCenterAlgebra H).closure_eq] at h
  exact fun _ => h (mem_univ _)

def completeCenterEquiv : CompleteCenter H ≃⋆ₐ[ℂ] C₀(Center H,ℂ) :=
  StarAlgEquiv.ofBijective (completeCenterHom H) ⟨(completeCenterHom_isometry H).injective,completeCenterHom_surjective H⟩

def affineCenterTarget (P : FiniteAffineStage H) : FiniteCenterStage H P →⋆ₙₐ[ℂ] HilbertAlgebra H :=
  (hilbertStageInclude H P).comp (stageCenterHom (finiteAffineDim H P))

omit [CompleteSpace H] in
theorem affineCenterTarget_compatible (P Q : FiniteAffineStage H) (h : P ≤ Q) (f : FiniteCenterStage H P) :
    affineCenterTarget H Q (affineCenterSystem H P Q h f) = affineCenterTarget H P f := by
  change hilbertStageInclude H Q (stageCenterFunction (affineCenterSystem H P Q h f)) =
    hilbertStageInclude H P (stageCenterFunction f)
  change hilbertStageInclude H Q (stageCenterFunction (affineCenterPullHom (finiteStageEmbedding h) (finiteStageOffset h) f)) = _
  rw [← finiteAffineTransition_center,hilbertStageInclude_map]

def completeCenterTarget : CompleteCenter H →⋆ₙₐ[ℂ] HilbertAlgebra H :=
  @IsometricLimit.completeStageLift (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (FiniteCenterStage H) (finiteCenterCStar H) (affineCenterSystem H) (affineCenterDirectedSystem H) (affineCenterSystemFact H)
    (HilbertAlgebra H) (hilbertAlgebraCStar H) (affineCenterTarget H) (affineCenterTarget_compatible H)

theorem completeCenterTarget_stage (P : FiniteAffineStage H) (f : FiniteCenterStage H P) :
    completeCenterTarget H (completeCenterStageInclude H P f) = affineCenterTarget H P f :=
  @IsometricLimit.completeStageLift_include (FiniteAffineStage H) inferInstance inferInstance inferInstance
    (FiniteCenterStage H) (finiteCenterCStar H) (affineCenterSystem H) (affineCenterDirectedSystem H) (affineCenterSystemFact H)
    (HilbertAlgebra H) (hilbertAlgebraCStar H) (affineCenterTarget H) (affineCenterTarget_compatible H) P f

def hilbertAlgebraCentralHom : C₀(Center H,ℂ) →⋆ₙₐ[ℂ] HilbertAlgebra H :=
  (completeCenterTarget H).comp (completeCenterEquiv H).symm.toNonUnitalStarAlgHom

theorem hilbertAlgebraCentralHom_stage (P : FiniteAffineStage H) (f : FiniteCenterStage H P) :
    hilbertAlgebraCentralHom H (finiteAffineCenterHom H P f) = hilbertStageInclude H P (stageCenterFunction f) := by
  rw [← completeCenterHom_stage H P f]
  change completeCenterTarget H ((completeCenterEquiv H).symm ((completeCenterEquiv H) (completeCenterStageInclude H P f))) = _
  rw [StarAlgEquiv.symm_apply_apply,completeCenterTarget_stage]
  rfl

omit [CompleteSpace H] in
theorem affineCenterTarget_commute (P Q : FiniteAffineStage H) (f : FiniteCenterStage H P) (g : finiteAffineAlg Q) :
    Commute (affineCenterTarget H P f) (hilbertStageInclude H Q g) := by
  obtain ⟨R,hP,hQ⟩ := exists_ge_ge P Q
  rw [← affineCenterTarget_compatible H P R hP f,← hilbertStageInclude_map H Q R hQ g]
  exact (stageCenterFunction_commute (affineCenterSystem H P R hP f) (finiteAffineTransition hQ g)).map (hilbertStageInclude H R)

omit [CompleteSpace H] in
theorem affineCenterTarget_commute_all (P : FiniteAffineStage H) (f : FiniteCenterStage H P) (x : HilbertAlgebra H) :
    Commute (affineCenterTarget H P f) x := by
  have hc : IsClosed {y : HilbertAlgebra H | Commute (affineCenterTarget H P f) y} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  apply hc.closure_subset_iff.mpr _ ((dense_hilbertStageIncludes H) x)
  intro y hy
  obtain ⟨Q,g,rfl⟩ := mem_iUnion.mp hy
  exact affineCenterTarget_commute H P Q f g

theorem completeCenterTarget_central (f : CompleteCenter H) (x : HilbertAlgebra H) :
    Commute (completeCenterTarget H f) x := by
  have hF : Continuous (completeCenterTarget H) :=
    AlgebraCompletion.continuous_of_contracting (A:=CompleteCenter H) (B:=HilbertAlgebra H) _
      (NonUnitalStarAlgHom.norm_apply_le (A:=CompleteCenter H) (B:=HilbertAlgebra H) _)
  have hc : IsClosed {z : CompleteCenter H | Commute (completeCenterTarget H z) x} :=
    isClosed_eq (hF.mul continuous_const) (continuous_const.mul hF)
  apply hc.closure_subset_iff.mpr _ ((dense_completeCenterStageIncludes H) f)
  intro z hz
  obtain ⟨P,g,rfl⟩ := mem_iUnion.mp hz
  rw [Set.mem_ofPred_eq,completeCenterTarget_stage]
  exact affineCenterTarget_commute_all H P g x

theorem hilbertAlgebraCentralHom_commute (f : C₀(Center H,ℂ)) (x : HilbertAlgebra H) :
    Commute (hilbertAlgebraCentralHom H f) x :=
  completeCenterTarget_central H _ x

theorem hilbertAlgebraCentralHom_nonDegenerate :
    Dense {a : HilbertAlgebra H | ∃ f b, hilbertAlgebraCentralHom H f*b=a} := by
  have he : (⋃ P, range (hilbertStageInclude H P) : Set (HilbertAlgebra H)) ⊆
      closure {a : HilbertAlgebra H | ∃ f b, hilbertAlgebraCentralHom H f*b=a} := by
    intro x hx
    obtain ⟨P,g,rfl⟩ := mem_iUnion.mp hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y,⟨f,b,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (stageCenter_nonDegenerate (finiteAffineDim H P) g) ε hε
    refine ⟨hilbertStageInclude H P (stageCenterFunction f*b),⟨finiteAffineCenterHom H P f,hilbertStageInclude H P b,?_⟩,?_⟩
    · rw [hilbertAlgebraCentralHom_stage,map_mul]
    · rw [dist_eq_norm g (stageCenterFunction f*b)] at hy
      rw [dist_eq_norm (hilbertStageInclude H P g) (hilbertStageInclude H P (stageCenterFunction f*b))]
      rw [← map_sub (hilbertStageInclude H P),norm_hilbertStageInclude]
      exact hy
  intro a
  exact closure_minimal he isClosed_closure (dense_hilbertStageIncludes H a)

end Bost.Amenable.HigsonKasparov
