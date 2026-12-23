module

public import Bost.Amenable.HigsonKasparovDeformationNorm
public import Bost.Amenable.HigsonKasparovDeformationSuspension
public import Bost.Amenable.HigsonKasparovContinuousField
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

@[expose] public noncomputable section

open Filter Topology ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def timeCut (a : Time) : ℂ := ((1-(a:ℝ) : ℝ) : ℂ)

theorem norm_timeCut_le (a : Time) : ‖timeCut a‖ ≤ 1 := by
  rw [timeCut,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [a.property.1,a.property.2]

theorem continuous_timeCut : Continuous timeCut :=
  Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)

theorem tendsto_timeCut : Tendsto timeCut zeroFilter (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub time_tendsto_zero
  rw [sub_zero] at h
  exact (Complex.continuous_ofReal.tendsto 1).comp h

def cutField (x : DeformationAlgebra E) : Time →ᵇ Operators E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun a => timeCut a • x.val.2 a)
    (continuous_timeCut.smul x.val.2.continuous) ‖x.val.2‖ fun a => by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_timeCut_le a)).trans
        (x.val.2.norm_coe_le_norm a)

theorem cutField_apply (x : DeformationAlgebra E) (a : Time) :
    cutField x a=timeCut a • x.val.2 a := rfl

theorem cutSection_mem (x : DeformationAlgebra E) :
    ((x.val.1,cutField x) : Section E) ∈ deformationAlgebra := by
  let d : Section E := (0,cutField x-x.val.2)
  have hd (a : Time) : d.2 a=timeCut a • x.val.2 a-x.val.2 a := rfl
  have hv : d ∈ vanishingSections := by
    refine ⟨rfl,?_⟩
    change Tendsto (fun a : Time => d.2 a) zeroFilter (𝓝 0)
    simp only [hd]
    refine squeeze_zero_norm (a:=fun a => ‖timeCut a-1‖*‖x.val.2‖) (fun a => ?_) ?_
    · rw [show timeCut a • x.val.2 a-x.val.2 a=(timeCut a-1) • x.val.2 a by module,norm_smul]
      exact mul_le_mul_of_nonneg_left (x.val.2.norm_coe_le_norm a) (norm_nonneg _)
    · have h := ((tendsto_timeCut.sub (tendsto_const_nhds (x:=(1:ℂ)))).norm).mul_const ‖x.val.2‖
      rwa [sub_self,norm_zero,zero_mul] at h
  have hc (a : Time) : IsCompactOperator (d.2 a) := by
    rw [hd]
    have h := deformation_compact x.property a
    exact (h.smul (timeCut a)).sub h
  have h := (deformationAlgebra (E:=E)).add_mem (vanishing_in_deformation d hv hc) x.property
  have he : d+x.val=(x.val.1,cutField x) :=
    Prod.ext (ZeroAtInftyContinuousMap.ext fun _ => zero_add _)
      (BoundedContinuousFunction.ext fun _ => sub_add_cancel _ _)
  exact he ▸ h

def cutElement (x : DeformationAlgebra E) : DeformationAlgebra E :=
  ⟨(x.val.1,cutField x),cutSection_mem x⟩

theorem norm_cutElement_le (x : DeformationAlgebra E) : ‖cutElement x‖ ≤ ‖x‖ := by
  have h : ‖cutField x‖ ≤ ‖x.val.2‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg x.val.2)).mpr fun a => ?_
    rw [cutField_apply,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_timeCut_le a)).trans
      (x.val.2.norm_coe_le_norm a)
  change max ‖x.val.1‖ ‖cutField x‖ ≤ max ‖x.val.1‖ ‖x.val.2‖
  exact max_le_max le_rfl h

theorem cutElement_fst (x : DeformationAlgebra E) : (cutElement x).val.1=x.val.1 := rfl

theorem cutElement_snd_apply (x : DeformationAlgebra E) (a : Time) :
    (cutElement x).val.2 a=timeCut a • x.val.2 a := rfl

theorem deformation_add_snd_apply (x y : DeformationAlgebra E) (a : Time) :
    (x+y).val.2 a=x.val.2 a+y.val.2 a := rfl

theorem deformation_smul_snd_apply (c : ℂ) (x : DeformationAlgebra E) (a : Time) :
    (c • x).val.2 a=c • x.val.2 a := rfl

theorem cutElement_add (x y : DeformationAlgebra E) :
    cutElement (x+y)=cutElement x+cutElement y := by
  refine Subtype.ext (Prod.ext rfl (BoundedContinuousFunction.ext fun a => ?_))
  rw [cutElement_snd_apply,deformation_add_snd_apply,deformation_add_snd_apply,
    cutElement_snd_apply,cutElement_snd_apply]
  exact smul_add _ _ _

theorem cutElement_smul (c : ℂ) (x : DeformationAlgebra E) :
    cutElement (c • x)=c • cutElement x := by
  refine Subtype.ext (Prod.ext rfl (BoundedContinuousFunction.ext fun a => ?_))
  rw [cutElement_snd_apply,deformation_smul_snd_apply,deformation_smul_snd_apply,cutElement_snd_apply]
  exact smul_comm _ _ _

def cutLinear : DeformationAlgebra E →L[ℂ] DeformationAlgebra E :=
  LinearMap.mkContinuous
    { toFun := cutElement
      map_add' := cutElement_add
      map_smul' := cutElement_smul }
    1 fun x => (norm_cutElement_le x).trans_eq (one_mul _).symm

def cutMatrix (I : Type*) [Fintype I] [DecidableEq I] :
    CStarMatrix I I (DeformationAlgebra E) →L[ℂ] CStarMatrix I I (DeformationAlgebra E) where
  toFun M := CStarMatrix.ofMatrix fun i j => cutLinear (M i j)
  map_add' M N := CStarMatrix.ext fun i j => map_add cutLinear (M i j) (N i j)
  map_smul' c M := CStarMatrix.ext fun i j => map_smul cutLinear c (M i j)
  cont := by
    refine CStarMatrix.ofMatrixL.continuous.comp (continuous_pi fun i => continuous_pi fun j => ?_)
    have h : Continuous fun M : CStarMatrix I I (DeformationAlgebra E) => M i j :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (CStarMatrix.ofMatrixL (m:=I) (n:=I) (A:=DeformationAlgebra E)).symm.continuous)
    exact cutLinear.continuous.comp h

theorem cutMatrix_apply {I : Type*} [Fintype I] [DecidableEq I]
    (M : CStarMatrix I I (DeformationAlgebra E)) (i j : I) :
    cutMatrix I M i j=cutElement (M i j) := rfl

def cutSuspended {I : Type*} [Fintype I] [DecidableEq I]
    (x : C₀(ℝ,CStarMatrix I I (DeformationAlgebra E))) :
    C₀(ℝ,CStarMatrix I I (DeformationAlgebra E)) :=
  ⟨⟨fun t => cutMatrix I (x t),(cutMatrix (E:=E) I).continuous.comp (map_continuous x)⟩,by
    have h := ((cutMatrix (E:=E) I).continuous.tendsto 0).comp
      (ZeroAtInftyContinuousMapClass.zero_at_infty x)
    rwa [map_zero] at h⟩

theorem cutSuspended_apply {I : Type*} [Fintype I] [DecidableEq I]
    (x : C₀(ℝ,CStarMatrix I I (DeformationAlgebra E))) (t : ℝ) (i j : I) :
    cutSuspended x t i j=cutElement (x t i j) := rfl

theorem suspendedMatrixEvaluateAt_cutSuspended {I : Type*} [Fintype I] [DecidableEq I]
    (x : C₀(ℝ,CStarMatrix I I (DeformationAlgebra E))) :
    suspendedMatrixEvaluateAt (I:=I) (E:=E) ContinuousField.endTime (cutSuspended x)=0 := by
  refine ZeroAtInftyContinuousMap.ext fun t => CStarMatrix.ext fun i j => ?_
  change timeCut ContinuousField.endTime • (x t i j).val.2 ContinuousField.endTime=0
  have h₁ : timeCut ContinuousField.endTime=0 := by
    simp only [timeCut,ContinuousField.endTime,sub_self,Complex.ofReal_zero]
  rw [h₁]
  exact ContinuousLinearMap.ext fun v =>
    zero_smul ℂ ((x t i j).val.2 ContinuousField.endTime v)

theorem suspendedMatrixEvaluateZero_cutSuspended {I : Type*} [Fintype I] [DecidableEq I]
    (x : C₀(ℝ,CStarMatrix I I (DeformationAlgebra E))) :
    suspendedMatrixEvaluateZero (I:=I) (E:=E) (cutSuspended x)=
      suspendedMatrixEvaluateZero (I:=I) (E:=E) x :=
  ZeroAtInftyContinuousMap.ext fun _ => CStarMatrix.ext fun _ _ => rfl

theorem exists_lift_of_invariant {F B : Type*} [NonUnitalCStarAlgebra F] [NonUnitalCStarAlgebra B]
    (ψ : F →⋆ₙₐ[ℂ] B) (hψ : Function.Surjective ψ) (S : NonUnitalStarSubalgebra ℂ F) (T : F → F)
    (hT : ∀ x,T x ∈ S) (hψT : ∀ x,ψ (T x)=ψ x) (f : B) : ∃ x : S,ψ x.val=f := by
  obtain ⟨x,hx⟩ := hψ f
  exact ⟨⟨T x,hT x⟩,(hψT x).trans hx⟩

end Bost.Amenable.HigsonKasparov.Deformation
