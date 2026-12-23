module

public import Bost.Amenable.HigsonKasparovAffineStage
public import Bost.Amenable.HigsonKasparovCompression
public import Bost.Amenable.HigsonKasparovDiagonalTensor
public import Bost.Amenable.HigsonKasparovEigenField
public import Bost.Amenable.HigsonKasparovFieldContinuity
public import Bost.Amenable.HigsonKasparovTwist
public import Bost.Amenable.HigsonKasparovConjugation
public import Bost.Amenable.HigsonKasparovDeformationStage
public import Bost.Amenable.HigsonKasparovDeformationCoefficients

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Metric
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H)

abbrev StageFiber := Fock (RealVec (finiteAffineDim H P))

abbrev StageNormal := Fock P.val.directionᗮ

def stageSplitting : H ≃ₗᵢ[ℝ] WithLp 2 (P.val.directionᗮ × RealVec (finiteAffineDim H P)) :=
  P.val.direction.orthogonalDecomposition.trans
    ((LinearIsometryEquiv.withLpProdComm 2 ℝ P.val.direction P.val.directionᗮ).trans
      (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ P.val.directionᗮ)
        (finiteAffineLinearChart H P).symm))

def stageShift (a : Ioi (0:ℝ)) : H := (Real.sqrt a.val)⁻¹ • (finiteAffineOrigin H P : H)

def stageUnitary (a : Ioi (0:ℝ)) :
    TensorFock P.val.directionᗮ (RealVec (finiteAffineDim H P)) ≃ₗᵢ[ℂ] Fock H :=
  (twist _ _).trans ((split.symm).trans ((secondQuantizationEquiv (stageSplitting P).symm).trans
    (translation (stageShift P a))))

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem continuous_stageUnitary
    (z : TensorFock P.val.directionᗮ (RealVec (finiteAffineDim H P))) :
    Continuous fun a : Ioi (0:ℝ) => stageUnitary P a z := by
  have hc : Continuous fun a : Ioi (0:ℝ) => stageShift P a := by
    unfold stageShift
    exact ((Real.continuous_sqrt.comp continuous_subtype_val).inv₀ fun a =>
      Real.sqrt_ne_zero'.mpr a.property).smul continuous_const
  exact (continuous_translation _).comp hc

abbrev SpinSpace := DeformationSpinor (finiteAffineDim H P)

def fiberUnitary (a : Ioi (0:ℝ)) : SpinSpace P ≃ₗᵢ[ℂ] StageFiber P :=
  (Schrodinger.schrodingerAt (finiteAffineDim H P) a.val a.property).symm

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem continuous_fiberUnitary (ξ : SpinSpace P) :
    Continuous fun a : Ioi (0:ℝ) => fiberUnitary P a ξ :=
  continuous_symm_apply
    (fun a : Ioi (0:ℝ) => Schrodinger.schrodingerAt (finiteAffineDim H P) a.val a.property)
    (fun x => Schrodinger.continuous_schrodingerAt x) ξ

def spinRep (a : Ioi (0:ℝ)) :
    (SpinSpace P →L[ℂ] SpinSpace P) →⋆ₙₐ[ℂ] (StageFiber P →L[ℂ] StageFiber P) :=
  (fiberUnitary P a).conjStarAlgEquiv.toStarAlgHom.toNonUnitalStarAlgHom

def normalWeight : Diagonalization (h.compress P.val.direction).domain
    (h.compress P.val.direction).weight (h.compress P.val.direction).Index :=
  (h.compress P.val.direction).diagonalization

def normalData (a : Ioi (0:ℝ)) := (normalWeight h P).perturb (Real.sqrt a.val) a.val

omit [TopologicalSpace.SeparableSpace H] in
theorem normalWeight_nonneg (i) : 0 ≤ (normalWeight h P).weight i :=
  (h.compress P.val.direction).energy_nonneg i

omit [TopologicalSpace.SeparableSpace H] in
theorem sqrt_le_normalData (a : Ioi (0:ℝ)) (i) :
    Real.sqrt a.val ≤ (normalData h P a).weight i := by
  change Real.sqrt a.val ≤ Real.sqrt a.val*(1+a.val*(normalWeight h P).weight i)
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
    (le_add_of_nonneg_right (mul_nonneg (le_of_lt a.property) (normalWeight_nonneg h P i)))

omit [TopologicalSpace.SeparableSpace H] in
theorem tendsto_normalData (a : Ioi (0:ℝ)) (x : ℝ) :
    Tendsto (fun j => |(normalData h P a).eigenValue x j|) cofinite atTop := by
  have hs : 0<Real.sqrt a.val := Real.sqrt_pos.mpr a.property
  have hw (i) : 0<(normalData h P a).weight i := hs.trans_le (sqrt_le_normalData h P a i)
  have ht : Tendsto (fun i => (normalData h P a).weight i) cofinite atTop := by
    refine tendsto_atTop_mono (fun i => ?_)
      (Tendsto.const_mul_atTop (mul_pos hs a.property) (h.compress P.val.direction).tendsto_energy)
    change Real.sqrt a.val*a.val*(normalWeight h P).weight i ≤
      Real.sqrt a.val*(1+a.val*(normalWeight h P).weight i)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hs.le
  refine (normalData h P a).tendsto_abs_eigenValue x (fun R => ?_) (m:=a.val) a.property
    fun i => ?_
  · have h₁ := ht.eventually (eventually_gt_atTop (Real.sqrt |R|))
    rw [eventually_cofinite] at h₁
    refine h₁.subset fun i hi => ?_
    change ¬Real.sqrt |R|<(normalData h P a).weight i
    refine not_lt.mpr ?_
    rw [← Real.sqrt_sq (hw i).le]
    exact Real.sqrt_le_sqrt (le_trans hi (le_abs_self R))
  · calc
      a.val=Real.sqrt a.val^2 := (Real.sq_sqrt (le_of_lt a.property)).symm
      _ ≤ (normalData h P a).weight i^2 := pow_le_pow_left₀ hs.le (sqrt_le_normalData h P a i) 2

def stageSpectral (a : Ioi (0:ℝ)) :
    C₀(ℝ,SpinSpace P →L[ℂ] SpinSpace P) →⋆ₙₐ[ℂ]
      C₀(ℝ,TensorFock P.val.directionᗮ (RealVec (finiteAffineDim H P)) →L[ℂ]
        TensorFock P.val.directionᗮ (RealVec (finiteAffineDim H P))) :=
  spectralField (spinRep P a) (normalData h P a).oddTransform.fieldHom
    (fun x => (normalData h P a).eigenBasis x) (fun x => (normalData h P a).eigenValue x)
    fun x g j => (normalData h P a).fieldHom_eigenBasis x g j

def stageEmbedding (a : Ioi (0:ℝ)) :
    C₀(ℝ,SpinSpace P →L[ℂ] SpinSpace P) →⋆ₙₐ[ℂ] C₀(ℝ,Fock H →L[ℂ] Fock H) :=
  (mapDeformationC0 (stageUnitary P a).conjStarAlgEquiv.toStarAlgHom.toNonUnitalStarAlgHom).comp
    (stageSpectral h P a)

omit [TopologicalSpace.SeparableSpace H] in
theorem stageEmbedding_apply (a : Ioi (0:ℝ)) (z : C₀(ℝ,SpinSpace P →L[ℂ] SpinSpace P)) (x : ℝ) :
    stageEmbedding h P a z x=
      (stageUnitary P a).conjStarAlgEquiv (stageSpectral h P a z x) := rfl

omit [TopologicalSpace.SeparableSpace H] in
theorem norm_stageEmbedding_le (a : Ioi (0:ℝ)) (z : C₀(ℝ,SpinSpace P →L[ℂ] SpinSpace P)) :
    ‖stageEmbedding h P a z‖ ≤ ‖z‖ :=
  NonUnitalStarAlgHom.norm_apply_le (stageEmbedding h P a) z

omit [TopologicalSpace.SeparableSpace H] in
theorem norm_stageEmbedding (a : Ioi (0:ℝ)) (z : C₀(ℝ,SpinSpace P →L[ℂ] SpinSpace P)) :
    ‖stageEmbedding h P a z‖=‖z‖ := by
  refine le_antisymm (norm_stageEmbedding_le h P a z) ?_
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f:=z)]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t => ?_
  obtain ⟨j,hj⟩ := (normalData h P a).exists_eigenValue_vacuum
  have h₁ : ‖spinRep P a (z t)‖=‖z t‖ :=
    NonUnitalStarAlgHom.norm_map (spinRep P a) (fiberUnitary P a).conjStarAlgEquiv.injective (z t)
  have h₂ : ‖spinRep P a (z t)‖ ≤ ‖stageSpectral h P a z t‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b => ?_
    have h₃ : stageSpectral h P a z t (TensorHilbert.pure ((normalData h P a).eigenBasis t j) b)=
        TensorHilbert.pure ((normalData h P a).eigenBasis t j) (spinRep P a (z t) b) := by
      refine (spectralOp_pure _ _ _ z j b).trans ?_
      change TensorHilbert.pure ((normalData h P a).eigenBasis t j)
        (spinRep P a (z ((normalData h P a).eigenValue t j)) b)=_
      rw [hj t]
    have h₄ := (stageSpectral h P a z t).le_opNorm
      (TensorHilbert.pure ((normalData h P a).eigenBasis t j) b)
    rw [h₃,norm_pure,norm_pure,((normalData h P a).eigenBasis t).orthonormal.1 j,one_mul,
      one_mul] at h₄
    exact h₄
  have h₅ : ‖stageEmbedding h P a z t‖=‖stageSpectral h P a z t‖ :=
    NonUnitalStarAlgHom.norm_map
      (stageUnitary P a).conjStarAlgEquiv.toStarAlgHom.toNonUnitalStarAlgHom
      (stageUnitary P a).conjStarAlgEquiv.injective _
  change ‖z t‖ ≤ ‖stageEmbedding h P a z‖
  rw [← h₁]
  refine h₂.trans (h₅.symm.le.trans ?_)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (stageEmbedding h P a z).toBCF.norm_coe_le_norm t

omit [TopologicalSpace.SeparableSpace H] in
theorem compact_stageEmbedding (a : Ioi (0:ℝ)) (z : C₀(ℝ,SpinSpace P →L[ℂ] SpinSpace P))
    (hz : ∀ t,IsCompactOperator (z t)) (x : ℝ) : IsCompactOperator (stageEmbedding h P a z x) := by
  have h₁ : IsCompactOperator (stageSpectral h P a z x) := by
    refine compact_spectralOp _ _ _ (tendsto_normalData h P a x) z fun j => ?_
    change IsCompactOperator ((fiberUnitary P a).conjStarAlgEquiv (z _))
    exact ((hz _).comp_clm _).clm_comp (fiberUnitary P a).toContinuousLinearEquiv.toContinuousLinearMap
  change IsCompactOperator ((stageUnitary P a).conjStarAlgEquiv (stageSpectral h P a z x))
  exact (h₁.comp_clm _).clm_comp (stageUnitary P a).toContinuousLinearEquiv.toContinuousLinearMap

def elementaryOperator (g : C₀(ℝ,ℂ)) (T : SpinSpace P →L[ℂ] SpinSpace P) (a : Ioi (0:ℝ)) (x : ℝ) :
    TensorFock P.val.directionᗮ (RealVec (finiteAffineDim H P)) →L[ℂ]
      TensorFock P.val.directionᗮ (RealVec (finiteAffineDim H P)) :=
  tensorOp ((normalData h P a).oddTransform.fieldHom g x) (spinRep P a T)

omit [TopologicalSpace.SeparableSpace H] in
theorem stageSpectral_elementary (g : C₀(ℝ,ℂ)) (T : SpinSpace P →L[ℂ] SpinSpace P)
    (a : Ioi (0:ℝ)) (x : ℝ) :
    stageSpectral h P a (Bost.Analytic.scalarCoefficientSection g T) x=
      elementaryOperator h P g T a x :=
  spectralField_tensor _ _ _ _ _ g T x

end Bost.Amenable.HigsonKasparov
