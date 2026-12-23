module

public import Bost.KK.External.Module
public import Bost.Analytic.DenseHilbertModuleEquivalence

@[expose] public section

noncomputable section
open Bost.Analytic TopologicalSpace ContinuousLinearMap
open scoped TensorProduct

namespace Bost.KK.External


variable {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (M : HilbertModule ℂ B) (D : HilbertModule ℂ C)
    (φ : Unitization ℂ B →⋆ₙₐ[ℂ] D.adjointable)

local notation "H" => tensorModule M D φ
local notation "P" => tensorPreHilbert M D φ

def moduleTmulCLM : M.V →L[ℂ] D.V →L[ℂ] (H).V :=
  (LinearMap.mk₂ ℂ (moduleTmul M D φ)
    (fun x y z => by unfold moduleTmul; rw [TensorProduct.add_tmul,map_add])
    (fun r x z => by unfold moduleTmul; rw [← TensorProduct.smul_tmul',map_smul])
    (fun x y z => by unfold moduleTmul; rw [TensorProduct.tmul_add,map_add])
    (fun r x z => by unfold moduleTmul; rw [TensorProduct.tmul_smul,map_smul])).mkContinuous₂ 1
  fun x y => by
    change ‖moduleTmul M D φ x y‖ ≤ 1 * ‖x‖ * ‖y‖
    rw [one_mul]
    exact moduleTmul_bound M D φ x y

@[simp] theorem moduleTmulCLM_apply (x : M.V) (y : D.V) : moduleTmulCLM M D φ x y = moduleTmul M D φ x y := rfl

theorem moduleTmul_dense_span : Dense (Submodule.span ℂ (Set.range fun p : M.V × D.V => moduleTmul M D φ p.1 p.2) : Set (H).V) := by
  let S := Submodule.span ℂ (Set.range fun p : M.V × D.V => moduleTmul M D φ p.1 p.2)
  have hp : Set.range (P).embed ⊆ (S : Set (H).V) := by
    rintro _ ⟨x,rfl⟩
    change M.V ⊗[ℂ] D.V at x
    induction x using TensorProduct.inductionOn with
    | tmul x y => exact Submodule.subset_span ⟨(x,y),rfl⟩
    | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  exact (P).denseRange_embed.mono hp

variable {J K : Type*} (f : J → M.V) (g : K → D.V)
  (hf : Dense (Submodule.span ℂ (Set.range f) : Set M.V)) (hg : Dense (Submodule.span ℂ (Set.range g) : Set D.V))

include hf hg in
theorem moduleTmul_dense_generators : Dense (Submodule.span ℂ (Set.range fun p : J × K => moduleTmul M D φ (f p.1) (g p.2)) : Set (H).V) := by
  let S := (Submodule.span ℂ (Set.range fun p : J × K => moduleTmul M D φ (f p.1) (g p.2))).topologicalClosure
  have h₀ (j : J) (y : D.V) : moduleTmul M D φ (f j) y ∈ S := by
    let F := moduleTmulCLM M D φ (f j)
    have hv : Submodule.span ℂ (Set.range g) ≤ S.comap F.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(j,k),rfl⟩)
    change F y ∈ S
    exact closure_minimal hv ((Submodule.isClosed_topologicalClosure _).preimage F.continuous) (hg y)
  have h₁ (x : M.V) (y : D.V) : moduleTmul M D φ x y ∈ S := by
    let F := (moduleTmulCLM M D φ).flip y
    have hv : Submodule.span ℂ (Set.range f) ≤ S.comap F.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change F (f j) ∈ S
      exact h₀ j y
    change F x ∈ S
    exact closure_minimal hv ((Submodule.isClosed_topologicalClosure _).preimage F.continuous) (hf x)
  have hs : Submodule.span ℂ (Set.range fun p : M.V × D.V => moduleTmul M D φ p.1 p.2) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact h₁ x y
  exact fun z => closure_minimal hs (Submodule.isClosed_topologicalClosure _) (moduleTmul_dense_span M D φ z)

end Bost.KK.External
