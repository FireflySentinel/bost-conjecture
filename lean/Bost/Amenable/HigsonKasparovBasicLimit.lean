module

public import Bost.Amenable.HigsonKasparovBasicCompare
public import Bost.Amenable.HigsonKasparovStageFiber

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open FockSpace TensorHilbert Deformation

theorem conj_of_intertwine {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (TQ : Y ≃ₗᵢ[ℂ] Z) (TP : X ≃ₗᵢ[ℂ] Z) (K : X → Y) (h : ∀ η,TQ (K η)=TP η)
    (S : Y →L[ℂ] Y) (R : X →L[ℂ] X) (hS : ∀ η,S (K η)=K (R η)) :
    TQ.conjStarAlgEquiv S=TP.conjStarAlgEquiv R := by
  refine ContinuousLinearMap.ext fun χ => ?_
  change TQ (S (TQ.symm χ))=TP (R (TP.symm χ))
  have h₁ : TQ.symm χ=K (TP.symm χ) := by
    refine TQ.injective ?_
    rw [TQ.apply_symm_apply,h,TP.apply_symm_apply]
  rw [h₁,hS,h]

namespace CompactWeight

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (h : CompactWeight H) (V W : Submodule ℝ H) [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] (hVW : V ≤ W) (hW : Vᗮ ⊓ W ≤ h.domain) {n : ℕ}
  (U : RealVec n ≃ₗᵢ[ℝ] ↥(Vᗮ ⊓ W))

theorem spectralOp_block {E G B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NonUnitalCStarAlgebra B] (a : ℝ)
    (ec : WithLp 2 (E × RealVec n) ≃ₗᵢ[ℝ] G) (be : G)
    (ρ : B →⋆ₙₐ[ℂ] (Fock G →L[ℂ] Fock G)) (z : C₀(ℝ,B)) (g : C₀(ℝ,ℂ))
    (M : Fock E →L[ℂ] Fock E)
    (hz : ∀ t,ρ (z t)=(blockIsometry ec be).conjStarAlgEquiv
      (tensorOp M ((stageDirac n a).oddTransform.fieldHom g t)))
    (x : ℝ) (η : TensorFock Vᗮ E) :
    spectralOp (((h.compress W).diagonalization.perturb (Real.sqrt a) a).eigenBasis x) ρ
        (((h.compress W).diagonalization.perturb (Real.sqrt a) a).eigenValue x) z
        (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock Wᗮ)) (blockIsometry ec be)
          (middleIsometry (complementIsometry (sumSplitting V W hVW U)) η))=
      tensorCongr (LinearIsometryEquiv.refl ℂ (Fock Wᗮ)) (blockIsometry ec be)
        (middleIsometry (complementIsometry (sumSplitting V W hVW U))
          (tensorOp (((h.sumDiagonalization V W hVW hW U).perturb (Real.sqrt a)
            a).oddTransform.fieldHom g x) M η)) := by
  set A := (h.compress W).diagonalization.perturb (Real.sqrt a) a with hA
  set F := ((h.sumDiagonalization V W hVW hW U).perturb (Real.sqrt a) a).oddTransform.fieldHom g x
    with hF
  set J := complementIsometry (sumSplitting V W hVW U) with hJ
  set K := (middleIsometry (E:=E) J).trans
    (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock Wᗮ)) (blockIsometry ec be)) with hK
  have he : (spectralOp (A.eigenBasis x) ρ (A.eigenValue x) z).comp
        K.toLinearIsometry.toContinuousLinearMap=
      K.toLinearIsometry.toContinuousLinearMap.comp (tensorOp F M) := by
    refine complement_ext J (A.eigenBasis x) _ _ fun j d v => ?_
    change spectralOp (A.eigenBasis x) ρ (A.eigenValue x) z
        (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock Wᗮ)) (blockIsometry ec be)
          (middleIsometry J (TensorHilbert.pure
            (J.symm (TensorHilbert.pure (A.eigenBasis x j) d)) v)))=
      tensorCongr (LinearIsometryEquiv.refl ℂ (Fock Wᗮ)) (blockIsometry ec be)
        (middleIsometry J (tensorOp F M (TensorHilbert.pure
          (J.symm (TensorHilbert.pure (A.eigenBasis x j) d)) v)))
    have h₁ : F (J.symm (TensorHilbert.pure (A.eigenBasis x j) d))=
        J.symm (TensorHilbert.pure (A.eigenBasis x j)
          ((stageDirac n a).oddTransform.fieldHom g (A.eigenValue x j) d)) := by
      refine J.injective ?_
      rw [J.apply_symm_apply,hF,hJ,h.complementIsometry_sumField V W hVW hW U,← hJ,
        J.apply_symm_apply]
      exact blockSpectral_pure h W a g x j d
    rw [tensorOp_pure,h₁,middleIsometry_pure,middleIsometry_pure,tensorCongr_pure,
      tensorCongr_pure,LinearIsometryEquiv.coe_refl,id_eq,spectralOp_pure,hz]
    refine congrArg (TensorHilbert.pure (A.eigenBasis x j)) ?_
    change blockIsometry ec be (tensorOp M ((stageDirac n a).oddTransform.fieldHom g
      (A.eigenValue x j)) ((blockIsometry ec be).symm
        (blockIsometry ec be (TensorHilbert.pure v d))))=_
    rw [LinearIsometryEquiv.symm_apply_apply,tensorOp_pure]
  exact DFunLike.congr_fun he η

theorem tendsto_norm_sumField [SeparableSpace H] (g : C₀(ℝ,ℂ)) :
    Tendsto (fun a : {α : ℝ // 0<α} =>
      ‖((h.sumDiagonalization V W hVW hW U).perturb (Real.sqrt a.val)
          a.val).oddTransform.fieldHom g-
        ((h.compress V).diagonalization.perturb (Real.sqrt a.val) a.val).oddTransform.fieldHom g‖)
      (comap Subtype.val (𝓝 0)) (𝓝 0) := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  exact Diagonalization.tendsto_fieldHom_perturbation (h.sumDiagonalization V W hVW hW U)
    (h.compress V).diagonalization (h.sumDiagonalization_weight_nonneg V W hVW hW U)
    (h.compressError V W hW) (h.compressError_selfAdjoint V W hW)
    (h.compress_weight_eq_sum V W hW) (fun a => Real.sqrt a.val)
    (fun a => Real.sqrt_pos.mpr a.property) g

end CompactWeight

section Stage

attribute [local irreducible] finiteAffineDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H) (P Q : FiniteAffineStage H)
  (hVW : P.val.direction ≤ Q.val.direction)
  (hW : P.val.directionᗮ ⊓ Q.val.direction ≤ h.domain) {n : ℕ}
  (U : RealVec n ≃ₗᵢ[ℝ] ↥(P.val.directionᗮ ⊓ Q.val.direction))
  (ec : WithLp 2 (RealVec (finiteAffineDim H P) × RealVec n) ≃ₗᵢ[ℝ]
    RealVec (finiteAffineDim H Q))

omit [TopologicalSpace.SeparableSpace H] in
theorem stageEmbedding_block (a : Ioi (0:ℝ)) (be : RealVec (finiteAffineDim H Q))
    (hb : (stageSplitting Q).symm (WithLp.toLp 2 (0,be))+stageShift Q a=stageShift P a)
    (hL : ∀ (u : Q.val.directionᗮ) (v : RealVec (finiteAffineDim H P)) (d : RealVec n),
      (stageSplitting Q).symm (WithLp.toLp 2 (u,ec (WithLp.toLp 2 (v,d))))=
        (stageSplitting P).symm (WithLp.toLp 2 (CompactWeight.sumSplitting P.val.direction
          Q.val.direction hVW U (WithLp.toLp 2 (u,d)),v)))
    (z : C₀(ℝ,SpinSpace Q →L[ℂ] SpinSpace Q)) (g : C₀(ℝ,ℂ))
    (M : StageFiber P →L[ℂ] StageFiber P)
    (hz : ∀ t,spinRep Q a (z t)=(blockIsometry ec be).conjStarAlgEquiv
      (tensorOp M ((stageDirac n a.val).oddTransform.fieldHom g t))) (x : ℝ) :
    stageEmbedding h Q a z x=(stageUnitary P a).conjStarAlgEquiv
      (tensorOp (((h.sumDiagonalization P.val.direction Q.val.direction hVW hW U).perturb
        (Real.sqrt a.val) a.val).oddTransform.fieldHom g x) M) := by
  refine conj_of_intertwine (stageUnitary Q a) (stageUnitary P a)
    (fun η => tensorCongr (LinearIsometryEquiv.refl ℂ (Fock Q.val.directionᗮ))
      (blockIsometry ec be) (middleIsometry (complementIsometry
        (CompactWeight.sumSplitting P.val.direction Q.val.direction hVW U)) η))
    (fun η => ?_) (stageSpectral h Q a z x) _ (fun η => ?_)
  · refine (stageIsometry_middle
      (CompactWeight.sumSplitting P.val.direction Q.val.direction hVW U) ec (stageSplitting P)
      (stageSplitting Q) (stageShift P a) (stageShift Q a) be hb hL
      (middleIsometry (complementIsometry
        (CompactWeight.sumSplitting P.val.direction Q.val.direction hVW U)) η)).trans ?_
    exact congrArg (stageUnitary P a) (LinearIsometryEquiv.symm_apply_apply _ η)
  · exact h.spectralOp_block P.val.direction Q.val.direction hVW hW U a.val ec be (spinRep Q a)
      z g M hz x η

omit [TopologicalSpace.SeparableSpace H] in
theorem norm_stageEmbedding_compare (a : Ioi (0:ℝ)) (be : RealVec (finiteAffineDim H Q))
    (hb : (stageSplitting Q).symm (WithLp.toLp 2 (0,be))+stageShift Q a=stageShift P a)
    (hL : ∀ (u : Q.val.directionᗮ) (v : RealVec (finiteAffineDim H P)) (d : RealVec n),
      (stageSplitting Q).symm (WithLp.toLp 2 (u,ec (WithLp.toLp 2 (v,d))))=
        (stageSplitting P).symm (WithLp.toLp 2 (CompactWeight.sumSplitting P.val.direction
          Q.val.direction hVW U (WithLp.toLp 2 (u,d)),v)))
    (z : C₀(ℝ,SpinSpace Q →L[ℂ] SpinSpace Q)) (g : C₀(ℝ,ℂ))
    (T : SpinSpace P →L[ℂ] SpinSpace P)
    (hz : ∀ t,spinRep Q a (z t)=(blockIsometry ec be).conjStarAlgEquiv
      (tensorOp (spinRep P a T) ((stageDirac n a.val).oddTransform.fieldHom g t))) :
    ‖stageEmbedding h Q a z-
        stageEmbedding h P a (Bost.Analytic.scalarCoefficientSection (𝕜:=ℂ) g T)‖ ≤
      ‖((h.sumDiagonalization P.val.direction Q.val.direction hVW hW U).perturb
          (Real.sqrt a.val) a.val).oddTransform.fieldHom g-
        ((h.compress P.val.direction).diagonalization.perturb (Real.sqrt a.val)
          a.val).oddTransform.fieldHom g‖*‖T‖ := by
  set F := ((h.sumDiagonalization P.val.direction Q.val.direction hVW hW U).perturb
    (Real.sqrt a.val) a.val).oddTransform.fieldHom g with hF
  set A := ((h.compress P.val.direction).diagonalization.perturb (Real.sqrt a.val)
    a.val).oddTransform.fieldHom g with hA
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    fun x => ?_
  change ‖stageEmbedding h Q a z x-
    stageEmbedding h P a (Bost.Analytic.scalarCoefficientSection (𝕜:=ℂ) g T) x‖ ≤ _
  have h₁ : stageEmbedding h Q a z x=
      (stageUnitary P a).conjStarAlgEquiv (tensorOp (F x) (spinRep P a T)) :=
    stageEmbedding_block h P Q hVW hW U ec a be hb hL z g (spinRep P a T) hz x
  have h₂ : stageEmbedding h P a (Bost.Analytic.scalarCoefficientSection (𝕜:=ℂ) g T) x=
      (stageUnitary P a).conjStarAlgEquiv (tensorOp (A x) (spinRep P a T)) :=
    congrArg (stageUnitary P a).conjStarAlgEquiv (stageSpectral_elementary h P g T a x)
  rw [h₁,h₂,← map_sub,← tensorOp_sub_left]
  have h₃ : ‖(stageUnitary P a).conjStarAlgEquiv (tensorOp (F x-A x) (spinRep P a T))‖=
      ‖tensorOp (F x-A x) (spinRep P a T)‖ :=
    NonUnitalStarAlgHom.norm_map
      (stageUnitary P a).conjStarAlgEquiv.toStarAlgHom.toNonUnitalStarAlgHom
      (stageUnitary P a).conjStarAlgEquiv.injective _
  rw [h₃]
  refine (norm_tensorOp_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
  · have h₄ := (F-A).toBCF.norm_coe_le_norm x
    rwa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h₄
  · exact NonUnitalStarAlgHom.norm_apply_le (spinRep P a) T

include hW in
theorem tendsto_stageEmbedding_compare (g : C₀(ℝ,ℂ)) (be : Time → RealVec (finiteAffineDim H Q))
    (hb : ∀ a,(stageSplitting Q).symm (WithLp.toLp 2 (0,be a))+stageShift Q (positiveTime a)=
      stageShift P (positiveTime a))
    (hL : ∀ (u : Q.val.directionᗮ) (v : RealVec (finiteAffineDim H P)) (d : RealVec n),
      (stageSplitting Q).symm (WithLp.toLp 2 (u,ec (WithLp.toLp 2 (v,d))))=
        (stageSplitting P).symm (WithLp.toLp 2 (CompactWeight.sumSplitting P.val.direction
          Q.val.direction hVW U (WithLp.toLp 2 (u,d)),v)))
    (z : Time → C₀(ℝ,SpinSpace Q →L[ℂ] SpinSpace Q))
    (T : Time → SpinSpace P →L[ℂ] SpinSpace P) (C : ℝ) (hT : ∀ a,‖T a‖≤C)
    (hz : ∀ a t,spinRep Q (positiveTime a) (z a t)=
      (blockIsometry ec (be a)).conjStarAlgEquiv (tensorOp (spinRep P (positiveTime a) (T a))
        ((stageDirac n a.val).oddTransform.fieldHom g t))) :
    Tendsto (fun a => ‖stageEmbedding h Q (positiveTime a) (z a)-
        stageEmbedding h P (positiveTime a)
          (Bost.Analytic.scalarCoefficientSection (𝕜:=ℂ) g (T a))‖)
      zeroFilter (𝓝 0) := by
  have ht : Tendsto positiveTime zeroFilter (comap Subtype.val (𝓝 (0:ℝ))) :=
    tendsto_comap_iff.mpr tendsto_comap
  have h₁ := ((h.tendsto_norm_sumField P.val.direction Q.val.direction hVW hW U g).comp
    ht).mul_const C
  rw [zero_mul] at h₁
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) h₁
  refine (norm_stageEmbedding_compare h P Q hVW hW U ec (positiveTime a) (be a) (hb a) hL (z a) g
    (T a) (hz a)).trans ?_
  exact mul_le_mul_of_nonneg_left (hT a) (norm_nonneg _)

end Stage

end Bost.Amenable.HigsonKasparov
