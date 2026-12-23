module

public import Bost.Amenable.HigsonKasparovBoundedAction

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

namespace FockSpace

attribute [local irreducible] monomial

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : Submodule ℝ H} {h : D →ₗ[ℝ] H} {ι : Type*}

def actionOfBounded (c : Mode (⊤ : Submodule ℝ H) →₀ ℂ) : (H →L[ℝ] H) →+ Fock H :=
  AddMonoidHom.mk'
    (fun A => actMap ⊤ ((A : H →ₗ[ℝ] H) ∘ₗ (⊤ : Submodule ℝ H).subtype) c) fun A B => by
    rw [actMap,actMap,actMap,Finsupp.linearCombination_apply,Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply,← Finsupp.sum_add]
    refine Finsupp.sum_congr fun p _ => ?_
    rw [show (((A+B : H →L[ℝ] H) : H →ₗ[ℝ] H) ∘ₗ (⊤ : Submodule ℝ H).subtype)=
      (A : H →ₗ[ℝ] H) ∘ₗ (⊤ : Submodule ℝ H).subtype+
        (B : H →ₗ[ℝ] H) ∘ₗ (⊤ : Submodule ℝ H).subtype from rfl,image_add,smul_add]

theorem continuous_cons_apply {n : ℕ} (x : H) (w : Fin n → H) :
    Continuous fun A : H →L[ℝ] H => (Fin.cons (A x) w : Fin (n+1) → H) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact (ContinuousLinearMap.apply ℝ H x).continuous
  | succ i => exact continuous_const

theorem continuous_image (p : Mode (⊤ : Submodule ℝ H)) : Continuous fun A : H →L[ℝ] H =>
    image ⊤ ((A : H →ₗ[ℝ] H) ∘ₗ (⊤ : Submodule ℝ H).subtype) p := by
  have hl (j : Fin p.bosons) : Continuous fun A : H →L[ℝ] H =>
      lowVector ⊤ ((A : H →ₗ[ℝ] H) ∘ₗ (⊤ : Submodule ℝ H).subtype) p j :=
    (continuous_monomial _ _).comp (continuous_const.prodMk
      (continuous_cons_apply (p.boson j : H) fun i => (p.fermion i : H)))
  have hr (j : Fin p.fermions) : Continuous fun A : H →L[ℝ] H =>
      raiseVector ⊤ ((A : H →ₗ[ℝ] H) ∘ₗ (⊤ : Submodule ℝ H).subtype) p j :=
    (continuous_monomial _ _).comp ((continuous_cons_apply (p.fermion j : H)
      fun i => (p.boson i : H)).prodMk continuous_const)
  exact ((continuous_finsetSum Finset.univ fun j _ => hl j).add
    (continuous_finsetSum Finset.univ fun j _ => (hr j).const_smul ((-1:ℂ)^(j:ℕ)))).const_smul
      (Real.sqrt 2 : ℂ)

theorem actionOfBounded_apply (c : Mode (⊤ : Submodule ℝ H) →₀ ℂ) (A : H →L[ℝ] H) :
    actionOfBounded c A=actMap ⊤ ((A : H →ₗ[ℝ] H) ∘ₗ (⊤ : Submodule ℝ H).subtype) c := rfl

theorem continuous_actionOfBounded (c : Mode (⊤ : Submodule ℝ H) →₀ ℂ) :
    Continuous (actionOfBounded c) := by
  have h : (actionOfBounded c : (H →L[ℝ] H) → Fock H)=fun A : H →L[ℝ] H => ∑ p ∈ c.support,
      c p • image ⊤ ((A : H →ₗ[ℝ] H) ∘ₗ (⊤ : Submodule ℝ H).subtype) p := by
    funext A
    exact Finsupp.linearCombination_apply ℂ c
  rw [h]
  exact continuous_finsetSum c.support fun p _ => (continuous_image p).const_smul (c p)

end FockSpace

end Bost.Amenable.HigsonKasparov
