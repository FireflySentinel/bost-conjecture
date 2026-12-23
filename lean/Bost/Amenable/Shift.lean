module

public import Bost.Amenable.HilbertOps

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal lp ComplexConjugate
open Filter Topology

namespace Bost.Amenable

universe w

section Ell

variable {ι : Type*} (σ : ι → ι) (hσ : Function.Injective σ)

include hσ in
theorem sum_comp_le (f : ℓ²(ι, ℂ)) (s : Finset ι) :
    ∑ i ∈ s, ‖f (σ i)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  have hs := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f (s.map ⟨σ, hσ⟩)
  simp only [h2, Real.rpow_two, Finset.sum_map, Function.Embedding.coeFn_mk] at hs
  exact hs

def pullL : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => f (σ i), memℓp_gen' (C := ‖f‖ ^ 2) fun s => by
        have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
        simp only [h2, Real.rpow_two]
        exact sum_comp_le σ hσ f s⟩
      map_add' := fun f g => by ext i; simp; rfl
      map_smul' := fun c f => by ext i; simp }
    1 (fun f => by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (E := fun _ : ι => ℂ) (p := 2) (by norm_num)
        (norm_nonneg f) fun s => ?_
      have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
      simp only [h2, Real.rpow_two, LinearMap.coe_mk, AddHom.coe_mk]
      exact sum_comp_le σ hσ f s)

@[simp] theorem pullL_apply (f : ℓ²(ι, ℂ)) (i : ι) : pullL σ hσ f i = f (σ i) := rfl

theorem norm_pullL_le : ‖pullL σ hσ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

def pushL : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) := ContinuousLinearMap.adjoint (pullL σ hσ)

theorem norm_pushL_le : ‖pushL σ hσ‖ ≤ 1 := by
  rw [pushL, ContinuousLinearMap.adjoint.norm_map]
  exact norm_pullL_le σ hσ

theorem pushL_single [DecidableEq ι] (i : ι) (a : ℂ) :
    pushL σ hσ (lp.single 2 i a) = lp.single 2 (σ i) a := by
  ext k
  have e : pushL σ hσ (lp.single 2 i a) k = ⟪lp.single 2 k (1 : ℂ), pushL σ hσ (lp.single 2 i a)⟫_ℂ := by
    rw [lp.inner_single_left]; simp
  rw [e, pushL, ContinuousLinearMap.adjoint_inner_right, lp.inner_single_right, pullL_apply,
    lp.single_apply, lp.single_apply]
  by_cases h : σ i = k
  · subst h; simp
  · simp [h, Ne.symm h]

theorem pullL_single_self [DecidableEq ι] (i : ι) (a : ℂ) :
    pullL σ hσ (lp.single 2 (σ i) a) = lp.single 2 i a := by
  ext k
  rw [pullL_apply, lp.single_apply, lp.single_apply]
  by_cases h : k = i
  · subst h; simp
  · simp [h, hσ.ne h]

theorem pullL_single_of_not_mem [DecidableEq ι] {j : ι} (hj : ∀ i, σ i ≠ j) (a : ℂ) :
    pullL σ hσ (lp.single 2 j a) = 0 := by
  ext k
  rw [pullL_apply, lp.single_apply]
  simp [hj k]

end Ell

end Bost.Amenable
