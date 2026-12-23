module

public import Bost.Amenable.HigsonKasparovAdaptedResolvent

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped InnerProductSpace LinearPMap

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H] [CompleteSpace H]
    (n : ℕ → ℕ)

theorem adaptedResolvent_inner_symm (x y : H) :
    ⟪adaptedResolvent H n x,y⟫_ℝ = ⟪x,adaptedResolvent H n y⟫_ℝ := by
  let L : (H →L[ℝ] H) →L[ℝ] ℝ := ((innerSL ℝ).flip y).comp (ContinuousLinearMap.apply ℝ H x)
  let R : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ H y)
  change L (∑' j,projectionResolventTerm H n j) = R (∑' j,projectionResolventTerm H n j)
  rw [L.map_tsum (summable_projectionResolventTerm H n),R.map_tsum (summable_projectionResolventTerm H n)]
  apply tsum_congr
  intro j
  change ⟪projectionResolventWeight j • finiteProjection H (n (j+1)) x,y⟫_ℝ =
    ⟪x,projectionResolventWeight j • finiteProjection H (n (j+1)) y⟫_ℝ
  rw [inner_smul_left,inner_smul_right]
  have h := (denseFiniteSpan H (n (j+1))).starProjection_isSymmetric x y
  exact congrArg (fun a : ℝ => projectionResolventWeight j*a) h

theorem adaptedResolvent_selfAdjoint : IsSelfAdjoint (adaptedResolvent H n) := by
  change (adaptedResolvent H n).adjoint = adaptedResolvent H n
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  exact (ContinuousLinearMap.adjoint_inner_left _ _ _).trans (adaptedResolvent_inner_symm H n x y).symm

theorem adaptedResolvent_positive (x : H) : 0 ≤ ⟪x,adaptedResolvent H n x⟫_ℝ := by
  rw [inner_adaptedResolvent]
  exact tsum_nonneg fun j => mul_nonneg (projectionResolventWeight_pos j).le (sq_nonneg _)

theorem adaptedResolvent_denseRange (hn : Tendsto n atTop atTop) : DenseRange (adaptedResolvent H n) := by
  have hK : (adaptedResolvent H n).ker = ⊥ :=
    (LinearMap.ker_eq_bot).mpr (adaptedResolvent_injective H n hn)
  have hAdj : (adaptedResolvent H n).adjoint = adaptedResolvent H n :=
    (adaptedResolvent_selfAdjoint H n).star_eq
  have hc : (adaptedResolvent H n).range.topologicalClosure = ⊤ := by
    apply (Submodule.orthogonal_eq_bot_iff).mp
    rw [Submodule.orthogonal_closure,ContinuousLinearMap.orthogonal_range,hAdj,hK]
  intro x
  exact (show x ∈ ((adaptedResolvent H n).range.topologicalClosure : Set H) from hc ▸ trivial)

def adaptedWeight (hn : Tendsto n atTop atTop) : H →ₗ.[ℝ] H where
  domain := (adaptedResolvent H n).range
  toFun := (LinearEquiv.ofInjective (adaptedResolvent H n).toLinearMap (adaptedResolvent_injective H n hn)).symm.toLinearMap

theorem adaptedWeight_domain (hn : Tendsto n atTop atTop) :
    (adaptedWeight H n hn).domain = (adaptedResolvent H n).range := rfl

def adaptedWeight_preimage (hn : Tendsto n atTop atTop) (x : H) : (adaptedWeight H n hn).domain :=
  ⟨adaptedResolvent H n x,⟨x,rfl⟩⟩

theorem adaptedWeight_apply_preimage (hn : Tendsto n atTop atTop) (x : H) :
    adaptedWeight H n hn (adaptedWeight_preimage H n hn x) = x :=
  (LinearEquiv.ofInjective (adaptedResolvent H n).toLinearMap (adaptedResolvent_injective H n hn)).symm_apply_apply x

theorem adaptedResolvent_weight (hn : Tendsto n atTop atTop) (x : (adaptedWeight H n hn).domain) :
    adaptedResolvent H n (adaptedWeight H n hn x) = (x : H) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (adaptedResolvent H n).toLinearMap
    (adaptedResolvent_injective H n hn)).apply_symm_apply x)

theorem adaptedWeight_selfAdjoint (hn : Tendsto n atTop atTop) : IsSelfAdjoint (adaptedWeight H n hn) := by
  let T := adaptedWeight H n hn
  have hD : Dense (T.domain : Set H) := adaptedResolvent_denseRange H n hn
  rw [LinearPMap.isSelfAdjoint_def]
  change T.adjoint = T
  apply le_antisymm
  · have hR (x : T.adjoint.domain) : adaptedResolvent H n (T.adjoint x) = (x : H) := by
      apply ext_inner_right ℝ
      intro y
      have hi := LinearPMap.adjoint_isFormalAdjoint hD x (adaptedWeight_preimage H n hn y)
      rw [adaptedWeight_apply_preimage] at hi
      exact (adaptedResolvent_inner_symm H n (T.adjoint x) y).trans hi
    refine ⟨fun x hx => ⟨T.adjoint ⟨x,hx⟩,hR ⟨x,hx⟩⟩,?_⟩
    intro x y h
    apply (adaptedResolvent_injective H n hn)
    exact (hR x).trans (h.trans (adaptedResolvent_weight H n hn y).symm)
  · apply LinearPMap.IsFormalAdjoint.le_adjoint hD
    intro x y
    rw [← adaptedResolvent_weight H n hn x,← adaptedResolvent_weight H n hn y]
    exact (adaptedResolvent_inner_symm H n (T x) (T y)).symm

theorem adaptedWeight_positive (hn : Tendsto n atTop atTop) (x : (adaptedWeight H n hn).domain) :
    0 ≤ ⟪(x : H),adaptedWeight H n hn x⟫_ℝ := by
  have h := adaptedResolvent_positive H n (adaptedWeight H n hn x)
  rw [adaptedResolvent_weight H n hn x,real_inner_comm] at h
  exact h

end Bost.Amenable.HigsonKasparov
