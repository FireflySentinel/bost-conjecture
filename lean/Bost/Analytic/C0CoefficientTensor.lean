module

public import Bost.Analytic.C0ElementaryCoefficients
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Analysis.RCLike.Basic

@[expose] public section

noncomputable section
open Filter ZeroAtInftyContinuousMap
open scoped TensorProduct Topology ZeroAtInfty

namespace Bost.Analytic

variable {𝕜 X V : Type*} [RCLike 𝕜] [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

def scalarCoefficientSection (φ : C₀(X, 𝕜)) (v : V) : C₀(X, V) where
  toFun x := φ x • v
  continuous_toFun := φ.continuous.smul continuous_const
  zero_at_infty' := by
    have h : Tendsto (fun a : 𝕜 => a • v) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun a : 𝕜 => a • v) := continuous_id.smul continuous_const
      simpa only [zero_smul] using hc.tendsto (0 : 𝕜)
    exact h.comp (zero_at_infty φ)

@[simp] theorem scalarCoefficientSection_apply (φ : C₀(X, 𝕜)) (v : V) (x : X) :
    scalarCoefficientSection φ v x = φ x • v := rfl

def scalarCoefficientBilinear : C₀(X, 𝕜) →ₗ[𝕜] V →ₗ[𝕜] C₀(X, V) where
  toFun φ :=
    { toFun := scalarCoefficientSection φ
      map_add' u v := ZeroAtInftyContinuousMap.ext fun x => smul_add (φ x) u v
      map_smul' r v := ZeroAtInftyContinuousMap.ext fun x => smul_comm (φ x) r v }
  map_add' φ ψ := LinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => add_smul (φ x) (ψ x) v
  map_smul' r φ := LinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => mul_smul r (φ x) v

def c0CoefficientTensor : C₀(X, 𝕜) ⊗[𝕜] V →ₗ[𝕜] C₀(X, V) :=
  TensorProduct.lift scalarCoefficientBilinear

@[simp] theorem c0CoefficientTensor_tmul (φ : C₀(X, 𝕜)) (v : V) :
    c0CoefficientTensor (φ ⊗ₜ[𝕜] v) = scalarCoefficientSection φ v :=
  TensorProduct.lift.tmul _ _

variable [T2Space X] [LocallyCompactSpace X] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]

theorem denseRange_c0CoefficientTensor :
    DenseRange (c0CoefficientTensor (𝕜 := 𝕜) (X := X) (V := V)) := by
  let T := c0CoefficientTensor (𝕜 := 𝕜) (X := X) (V := V)
  let R := T.range.restrictScalars ℝ
  refine dense_elementaryCoefficientSpan.mono ?_
  change (Submodule.span ℝ (elementaryCoefficientSections : Set C₀(X, V)) : Set C₀(X, V)) ⊆ (R : Set C₀(X, V))
  apply Submodule.span_le.mpr
  rintro _ ⟨φ, hφ, v, rfl⟩
  let φ' : C₀(X, 𝕜) :=
    ⟨⟨fun x => algebraMap ℝ 𝕜 (φ x), (algebraMap_isometry ℝ 𝕜).continuous.comp φ.continuous⟩, by
      have h := (algebraMap_isometry ℝ 𝕜).continuous.tendsto 0
      simp only [map_zero] at h
      exact h.comp hφ.is_zero_at_infty⟩
  change compactScalarAction φ hφ (ContinuousMap.const X v) ∈ T.range
  refine ⟨φ' ⊗ₜ[𝕜] v, ?_⟩
  change c0CoefficientTensor (φ' ⊗ₜ[𝕜] v) = _
  rw [c0CoefficientTensor_tmul]
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change (algebraMap ℝ 𝕜 (φ x)) • v = φ x • v
  exact algebraMap_smul 𝕜 (φ x) v

end Bost.Analytic
