module

public import Bost.KK.External.TensorDense
public import Bost.KK.External.TensorAlgebra
public import Bost.Analytic.C0CoefficientTensor

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Bost.Analytic Bost.LocallyCompact OAI.WeakPureInfiniteness
open scoped ZeroAtInfty

namespace Bost.KK.External

universe u v

section Density

variable {X U W : Type*} [TopologicalSpace X] [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private theorem tendsto_zero_of_dense_span (F : X → U →L[ℂ] W) (hF : ∀ x, ‖F x‖ ≤ 1)
    {S : Set U} (hS : Dense (Submodule.span ℂ S : Set U))
    (h₀ : ∀ z ∈ S, Tendsto (fun x => F x z) (cocompact X) (𝓝 0)) (z : U) :
    Tendsto (fun x => F x z) (cocompact X) (𝓝 0) := by
  have hSpan (w : U) (hw : w ∈ Submodule.span ℂ S) : Tendsto (fun x => F x w) (cocompact X) (𝓝 0) := by
    induction hw using Submodule.span_induction with
    | mem w hw => exact h₀ w hw
    | zero => simpa only [map_zero] using (tendsto_const_nhds : Tendsto (fun _ : X => (0 : W)) _ _)
    | add w w' _ _ h₁ h₂ => simpa only [map_add,add_zero] using h₁.add h₂
    | smul r w _ hw => simpa only [map_smul,smul_zero] using hw.const_smul r
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨w,hw,hzw⟩ := Metric.mem_closure_iff.mp (hS z) (ε/2) (half_pos hε)
  filter_upwards [(Metric.tendsto_nhds.mp (hSpan w hw)) (ε/2) (half_pos hε)] with x hx
  rw [dist_zero_right] at hx ⊢
  have hzw' : ‖z-w‖ < ε/2 := by simpa only [dist_eq_norm] using hzw
  have hdiff : ‖F x (z-w)‖ ≤ ‖z-w‖ :=
    ((F x).le_opNorm _).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hF x) (norm_nonneg (z-w)))
  have he : F x z = F x (z-w)+F x w := by rw [← map_add,sub_add_cancel]
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith)

end Density

section Coefficients

variable {X N D : Type u} [TopologicalSpace X] [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra D]

local notation "S" => MinimalTensor C₀(X,N) C₀(X,D)
local notation "R" => MinimalTensor N D

def c0EvalHom (A : Type u) [NonUnitalCStarAlgebra A] (x : X) : C₀(X,A) →⋆ₙₐ[ℂ] A where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def diagonalEval (x : X) : S →⋆ₙₐ[ℂ] R := minimalMapBoth (c0EvalHom N x) (c0EvalHom D x)

def diagonalEvalCLM (x : X) : S →L[ℂ] R :=
  ({ toFun := diagonalEval (N := N) (D := D) x
     map_add' := map_add (diagonalEval (N := N) (D := D) x)
     map_smul' := map_smul (diagonalEval (N := N) (D := D) x) } : S →ₗ[ℂ] R).mkContinuous 1
    (fun z => by
      change ‖diagonalEval (N := N) (D := D) x z‖ ≤ 1 * ‖z‖
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le (diagonalEval (N := N) (D := D) x) z)

theorem norm_diagonalEvalCLM_le (x : X) : ‖diagonalEvalCLM (N := N) (D := D) x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by
    change ‖diagonalEval (N := N) (D := D) x z‖ ≤ 1 * ‖z‖
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le (diagonalEval (N := N) (D := D) x) z)

@[simp] theorem diagonalEval_elementary (x : X) (f : C₀(X,N)) (g : C₀(X,D)) :
    diagonalEval x (minimalElementary f g) = minimalElementary (f x) (g x) :=
  minimalMapBoth_elementary (c0EvalHom N x) (c0EvalHom D x) f g

theorem continuous_diagonalEval (z : S) : Continuous fun x : X => diagonalEval x z := by
  change Continuous fun x : X => diagonalEvalCLM (N := N) (D := D) x z
  apply ContinuousKasparovCycle.continuous_of_dense_bounded_span (diagonalEvalCLM (N := N) (D := D)) 1 zero_le_one
    norm_diagonalEvalCLM_le dense_minimalElementary ?_ z
  rintro _ ⟨⟨f,g⟩,rfl⟩
  have hc := ((spatialBilinear N D).continuous₂.comp (f.continuous.prodMk g.continuous)).subtype_mk
    (fun x => spatialElementary_mem (f x) (g x))
  exact hc.congr fun x => (diagonalEval_elementary x f g).symm

theorem diagonalEval_zero_at_infty (z : S) : Tendsto (fun x : X => diagonalEval x z) (cocompact X) (𝓝 0) := by
  change Tendsto (fun x : X => diagonalEvalCLM (N := N) (D := D) x z) (cocompact X) (𝓝 0)
  apply tendsto_zero_of_dense_span (diagonalEvalCLM (N := N) (D := D)) norm_diagonalEvalCLM_le dense_minimalElementary ?_ z
  rintro _ ⟨⟨f,g⟩,rfl⟩
  have h := ((continuous_norm.tendsto (0:N)).comp f.zero_at_infty').mul
    ((continuous_norm.tendsto (0:D)).comp g.zero_at_infty')
  have h' : Tendsto (fun x => ‖f x‖ * ‖g x‖) (cocompact X) (𝓝 0) := by
    change Tendsto (fun x => ‖f.toFun x‖ * ‖g.toFun x‖) (cocompact X) (𝓝 0)
    simpa only [Function.comp_apply,norm_zero,mul_zero] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h') ε hε] with x hx
  rw [dist_zero_right] at hx ⊢
  change ‖diagonalEval x (minimalElementary f g)‖ < ε
  rw [diagonalEval_elementary]
  exact (norm_spatialElementary_le _ _).trans_lt (by simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hx)

def diagonalTensorHom : S →⋆ₙₐ[ℂ] C₀(X,R) where
  toFun z := ⟨⟨fun x => diagonalEval x z,continuous_diagonalEval z⟩,diagonalEval_zero_at_infty z⟩
  map_zero' := ZeroAtInftyContinuousMap.ext fun x => map_zero (diagonalEval x)
  map_add' a b := ZeroAtInftyContinuousMap.ext fun x => map_add (diagonalEval x) a b
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun x => map_mul (diagonalEval x) a b
  map_smul' r a := ZeroAtInftyContinuousMap.ext fun x => map_smul (diagonalEval x) r a
  map_star' a := ZeroAtInftyContinuousMap.ext fun x => map_star (diagonalEval x) a

@[simp] theorem diagonalTensorHom_apply (z : S) (x : X) : diagonalTensorHom z x = diagonalEval x z := rfl

end Coefficients

section Surjectivity

variable {X N D : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra D]

local notation "S" => MinimalTensor C₀(X,N) C₀(X,D)
local notation "R" => MinimalTensor N D
local instance diagonalTensorRReal : NormedSpace ℝ R := NormedSpace.complexToReal

private def compactScalarCoefficientCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (φ : C(X,ℝ)) (hφ : HasCompactSupport φ) : V →L[ℂ] C₀(X,V) := by
  let f : C₀(X,ℂ) := ⟨⟨fun x => (φ x : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩,
    (show Tendsto Complex.ofReal (𝓝 0) (𝓝 0) by simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto 0).comp hφ.is_zero_at_infty⟩
  exact ({ toFun := scalarCoefficientSection f
           map_add' a b := ZeroAtInftyContinuousMap.ext fun x => smul_add (f x) a b
           map_smul' r a := ZeroAtInftyContinuousMap.ext fun x => smul_comm (f x) r a } : V →ₗ[ℂ] C₀(X,V)).mkContinuous ‖f‖
    fun a => (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun x => by
      change ‖f x • a‖ ≤ ‖f‖ * ‖a‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (f.toBCF.norm_coe_le_norm x) (norm_nonneg _)

omit [T2Space X] [LocallyCompactSpace X] in
private theorem compactScalarCoefficientCLM_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (φ : C(X,ℝ)) (hφ : HasCompactSupport φ) (a : V) (x : X) :
    compactScalarCoefficientCLM φ hφ a x = (φ x : ℂ) • a := rfl

private theorem diagonalTensorHom_compactElementary (φ : C(X,ℝ)) (hφ : HasCompactSupport φ) (n : N) (d : D) :
    compactScalarCoefficientCLM φ hφ (minimalElementary n d) ∈ Set.range (diagonalTensorHom (X := X) (N := N) (D := D)) := by
  obtain ⟨θ,hθ,_,hθc,_⟩ := exists_continuous_one_zero_of_isCompact hφ.isCompact isClosed_empty (disjoint_empty _)
  let f := compactScalarCoefficientCLM φ hφ n
  let g := compactScalarCoefficientCLM θ hθc d
  refine ⟨minimalElementary f g,?_⟩
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [diagonalTensorHom_apply,diagonalEval_elementary,compactScalarCoefficientCLM_apply]
  change minimalElementary ((φ x : ℂ) • n) ((θ x : ℂ) • d) = (φ x : ℂ) • minimalElementary n d
  by_cases hx : x ∈ tsupport φ
  · rw [show θ x=1 from hθ hx,Complex.ofReal_one,one_smul]
    exact Subtype.ext (spatialElementary_smul_left _ _ _)
  · have hzero : φ x=0 := Function.notMem_support.mp (fun h => hx (subset_tsupport _ h))
    rw [hzero,Complex.ofReal_zero,zero_smul,zero_smul]
    exact Subtype.ext (spatialElementary_zero_left _)

theorem diagonalTensorHom_surjective : Function.Surjective (diagonalTensorHom (X := X) (N := N) (D := D)) := by
  let q : S →ₗ[ℂ] C₀(X,R) :=
    { toFun := diagonalTensorHom (X := X) (N := N) (D := D)
      map_add' := map_add (diagonalTensorHom (X := X) (N := N) (D := D))
      map_smul' := map_smul (diagonalTensorHom (X := X) (N := N) (D := D)) }
  let Z := q.range
  have hc : IsClosed (Z : Set C₀(X,R)) := nonUnitalStarHom_isClosed_range (diagonalTensorHom (X := X) (N := N) (D := D))
  have hScalar (φ : C(X,ℝ)) (hφ : HasCompactSupport φ) (r : R) : compactScalarCoefficientCLM φ hφ r ∈ Z := by
    let L := compactScalarCoefficientCLM (V := R) φ hφ
    have hspan : Submodule.span ℂ (Set.range fun p : N × D => minimalElementary p.1 p.2) ≤ Z.comap L.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨n,d⟩,rfl⟩
      exact diagonalTensorHom_compactElementary φ hφ n d
    exact (closure_minimal hspan (hc.preimage L.continuous) (dense_minimalElementary r) : L r ∈ Z)
  have hS : elementaryCoefficientSections ⊆ (Z.restrictScalars ℝ : Set C₀(X,R)) := by
    rintro _ ⟨φ,hφ,r,rfl⟩
    have he : compactScalarAction φ hφ (ContinuousMap.const X r) = compactScalarCoefficientCLM φ hφ r := by
      apply ZeroAtInftyContinuousMap.ext
      intro x
      rw [compactScalarAction_apply,compactScalarCoefficientCLM_apply]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) (φ x) r
    exact he.symm ▸ hScalar φ hφ r
  intro z
  exact (closure_minimal (Submodule.span_le.mpr hS) hc (dense_elementaryCoefficientSpan z) : z ∈ Z)

end Surjectivity

end Bost.KK.External
