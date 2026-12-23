module

public import Bost.Amenable.HigsonKasparovProjection
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

open Set Topology
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exists_weakVector_evaluation_ne {u v : WeakVectors H} (h : u ≠ v) : ∃ x, u x ≠ v x := by
  by_contra! h'
  apply h
  apply WeakDual.toStrongDual.injective
  exact ContinuousLinearMap.ext h'

theorem exists_finite_centerProjection_ne {z w : Center H} (h : z ≠ w) :
    ∃ (S : Submodule ℝ H) (_ : FiniteDimensional ℝ S),
      centerProjection S.subtypeₗᵢ z ≠ centerProjection S.subtypeₗᵢ w := by
  by_cases hr : height H z = height H w
  · by_cases h₁ : z.val.1.1 = w.val.1.1
    · have h₂ : z.val.1.2 ≠ w.val.1.2 := fun h₂ => h (Subtype.ext (Prod.ext (Prod.ext h₁ h₂) hr))
      obtain ⟨x,hx⟩ := exists_weakVector_evaluation_ne h₂
      let S : Submodule ℝ H := ℝ ∙ x
      let u : S := ⟨x,Submodule.subset_span (mem_singleton x)⟩
      exact ⟨S,inferInstance,fun e => hx (congrArg (fun y : Center S => y.val.1.2 u) e)⟩
    · obtain ⟨x,hx⟩ := exists_weakVector_evaluation_ne h₁
      let S : Submodule ℝ H := ℝ ∙ x
      let u : S := ⟨x,Submodule.subset_span (mem_singleton x)⟩
      exact ⟨S,inferInstance,fun e => hx (congrArg (fun y : Center S => y.val.1.1 u) e)⟩
  · exact ⟨⊥,inferInstance,fun e => hr (congrArg (height (⊥ : Submodule ℝ H)) e)⟩

theorem exists_c0_center_separation {z w : Center H} (h : z ≠ w) :
    ∃ f : C₀(Center H,ℂ), f z ≠ f w := by
  obtain ⟨φ,h₁,h₀,hφ,_⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x:=z)) (isClosed_singleton (x:=w)) (by simpa using h)
  let f : C₀(Center H,ℂ) :=
    ⟨⟨fun y => (φ y : ℂ),Complex.continuous_ofReal.comp φ.continuous⟩,
      (hφ.comp_left (by simp : Complex.ofReal (0:ℝ) = 0)).is_zero_at_infty⟩
  refine ⟨f,?_⟩
  change (φ z : ℂ) ≠ (φ w : ℂ)
  have h₁' : φ z = 1 := h₁ rfl
  have h₀' : φ w = 0 := h₀ rfl
  rw [h₁',h₀',Complex.ofReal_one,Complex.ofReal_zero]
  exact one_ne_zero

theorem finite_centerFunctions_separate {z w : Center H} (h : z ≠ w) :
    ∃ (S : Submodule ℝ H) (_ : FiniteDimensional ℝ S) (f : C₀(Center S,ℂ)),
      pullCenterFunction S.subtypeₗᵢ f z ≠ pullCenterFunction S.subtypeₗᵢ f w := by
  obtain ⟨S,hS,hs⟩ := exists_finite_centerProjection_ne h
  obtain ⟨f,hf⟩ := exists_c0_center_separation hs
  exact ⟨S,hS,f,hf⟩

end Bost.Amenable.HigsonKasparov
