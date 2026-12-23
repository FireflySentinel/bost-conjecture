module

public import Bost.Amenable.HigsonKasparovRealWeightPhase
public import Bost.KK.BottScalarPhase
public import Bost.KK.BottScalarPerturbation
public import Mathlib.Data.Finsupp.Encodable

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set ContinuousLinearMap Bost.KK
open scoped InnerProductSpace lp

namespace Bost.Amenable.HigsonKasparov

abbrev ExcitationIndex := Σ ν : Excitation, Finset (Fin ν.support.card)

def excitationBasisVector (i : ExcitationIndex) : ExcitationHilbert :=
  lp.single 2 i.1 (eK i.2)

theorem excitationBasisVector_orthonormal : Orthonormal ℂ excitationBasisVector := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨ν,s⟩ ⟨μ,t⟩
  by_cases h : ν=μ
  · subst μ
    have he : (⟨ν,s⟩ : ExcitationIndex)=⟨ν,t⟩ ↔ s=t := by
      simp only [Sigma.mk.inj_iff,heq_eq_eq,true_and]
    simp only [excitationBasisVector,lp.inner_single_left,lp.single_apply_self,inner_eK,he]
  · rw [ite_eq_right (fun e => h (congrArg Sigma.fst e)),excitationBasisVector,lp.inner_single_left,
      excitationBasisVector,lp.single_apply_ne _ _ _ h,inner_zero_right]

def excitationBasis : HilbertBasis ExcitationIndex ℂ ExcitationHilbert :=
  HilbertBasis.mkOfOrthogonalEqBot excitationBasisVector_orthonormal (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply lp.ext
    funext ν
    apply ext_inner_left (𝕜:=ℂ)
    intro y
    change ⟪y,x ν⟫_ℂ=⟪y,0⟫_ℂ
    rw [inner_zero_right,← (fb ν.support.card).sum_repr y, sum_inner]
    apply Finset.sum_eq_zero
    intro s _
    rw [inner_smul_left,fb_apply]
    have h := (Submodule.mem_orthogonal _ _).1 hx (excitationBasisVector ⟨ν,s⟩)
      (Submodule.subset_span ⟨⟨ν,s⟩,rfl⟩)
    rw [excitationBasisVector,lp.inner_single_left] at h
    rw [h,mul_zero])

instance excitationHilbertSeparable : SeparableSpace ExcitationHilbert := by
  have h := ((countable_range excitationBasis).isSeparable.span (R:=ℂ)).closure
  rw [← Submodule.topologicalClosure_coe,excitationBasis.dense_span,Submodule.top_coe] at h
  exact isSeparable_univ_iff.mp h

theorem norm_spinParity_le (m : ℕ) : ‖spinParity m‖ ≤ 1 := by
  have he : ‖spinParity m‖*‖spinParity m‖=‖(1 : SpinOps m)‖ := by
    rw [← CStarRing.norm_star_mul_self,star_spinParity,spinParity_sq]
  have h1 : ‖(1 : SpinOps m)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (spinParity m)]

def excitationGrading : ExcitationHilbert →L[ℂ] ExcitationHilbert :=
  HilbertSum.fromBlocks (fun ν => spinParity ν.support.card) 1 zero_le_one
    (fun ν => norm_spinParity_le ν.support.card)

theorem excitationGrading_star : star excitationGrading=excitationGrading := by
  rw [star_eq_adjoint,eq_comm,eq_adjoint_iff]
  apply HilbertSum.fromBlocks_symmetric
  intro ν x y
  rw [← adjoint_inner_right,← star_eq_adjoint,star_spinParity]

theorem excitationGrading_square : excitationGrading*excitationGrading=1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext ν
  exact congrArg (fun T : SpinOps ν.support.card => T (x ν)) (spinParity_sq ν.support.card)

theorem excitationGrading_vacuum : excitationGrading oscillatorVacuum=oscillatorVacuum := by
  apply lp.ext
  funext ν
  change spinParity ν.support.card (oscillatorVacuum ν)=oscillatorVacuum ν
  by_cases hν : ν=0
  · subst ν
    rw [oscillatorVacuum,lp.single_apply_self,spinParity_vacuum]
  · rw [oscillatorVacuum,lp.single_apply_ne _ _ _ hν,map_zero]

variable (w : ℕ → ℝ)

private theorem realWeightBlock_scaled_odd (ν : Excitation) (r : ℝ) (x : ExcitationSpin ν) :
    spinParity ν.support.card (r • realWeightBlock w ν x) =
      -(r • realWeightBlock w ν (spinParity ν.support.card x)) := by
  have he := congrArg (fun T : SpinOps ν.support.card => T x) (spinParity_clOp (realWeightVector w ν))
  change spinParity ν.support.card (realWeightBlock w ν x) =
    -(realWeightBlock w ν (spinParity ν.support.card x)) at he
  rw [map_smul_of_tower,he,smul_neg]

theorem realWeightPhase_odd : excitationGrading*realWeightPhase w =
    -(realWeightPhase w*excitationGrading) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext ν
  exact realWeightBlock_scaled_odd w ν ((Real.sqrt (realWeightEnergy w ν))⁻¹) (x ν)

theorem realWeightTransform_odd : excitationGrading*realWeightTransform w =
    -(realWeightTransform w*excitationGrading) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext ν
  exact realWeightBlock_scaled_odd w ν (realWeightScale w ν) (x ν)

open Bost.KK.BottScalarCycle

def realWeightPhaseData (hw : ∀ i, w i ≠ 0) : FredholmData (𝕜:=ℂ) ExcitationHilbert where
  grading := excitationGrading
  operator := realWeightPhase w
  grading_star := excitationGrading_star
  grading_square := excitationGrading_square
  operator_star := realWeightPhase_selfAdjoint w
  operator_odd := realWeightPhase_odd w
  compact_square := by
    rw [realWeightPhase_square w hw,show 1-InnerProductSpace.rankOne ℂ oscillatorVacuum oscillatorVacuum-1 =
      -InnerProductSpace.rankOne ℂ oscillatorVacuum oscillatorVacuum by abel]
    rw [InnerProductSpace.rankOne_def']
    exact ((isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ oscillatorVacuum)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ oscillatorVacuum)).neg

def realWeightTransformData (hw : ∀ i, 1 ≤ (w i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (w i)^2 ≤ R}.Finite) : FredholmData (𝕜:=ℂ) ExcitationHilbert where
  grading := excitationGrading
  operator := realWeightTransform w
  grading_star := excitationGrading_star
  grading_square := excitationGrading_square
  operator_star := realWeightTransform_selfAdjoint w
  operator_odd := realWeightTransform_odd w
  compact_square := by
    have he : realWeightTransform w*realWeightTransform w-1 =
        -(realWeightRoot w*realWeightRoot w) := by
      rw [← realWeightTransform_square_identity w]
      abel
    rw [he]
    exact ((realWeightRoot_compact w hw hp).comp_clm (realWeightRoot w)).neg

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem realWeightTransform_unitClass (X : Obj.{u} ℂ G) (hw : ∀ i, 1 ≤ (w i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (w i)^2 ≤ R}.Finite) :
    cls (cycle X ExcitationHilbert oscillatorVacuum oscillatorVacuum_norm
      (realWeightTransformData w hw hp)) = 𝟙 X := by
  have hpos (i : ℕ) : w i ≠ 0 := fun h => by
    have hh := hw i
    rw [h] at hh
    norm_num at hh
  exact (scalarPerturbation_class X ExcitationHilbert oscillatorVacuum oscillatorVacuum_norm
    (realWeightTransformData w hw hp) (realWeightPhaseData w hpos) rfl
    (realWeightPhaseDifference_compact w hw hp)).trans
    (phase_class X ExcitationHilbert oscillatorVacuum oscillatorVacuum_norm (realWeightPhaseData w hpos)
      excitationGrading_vacuum (realWeightPhase_vacuum w) (realWeightPhase_square w hpos))

end Bost.Amenable.HigsonKasparov
