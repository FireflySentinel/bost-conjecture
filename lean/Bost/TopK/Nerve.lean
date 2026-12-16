import Bost.TopK.Assembly
import Bost.OrHom.Subdivision

/-! # Evaluation on the geometric realization of the proper nerve -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}

open Telescope OrHom Proper Proper.Flag
variable {G : Type*} [Group G] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

def subdivision : Limit 𝕜 G (Nerve G) j ≃+ Limit 𝕜 G (Simplex G) j :=
  (Telescope.comparison.trans OrHom.subdivision).trans Telescope.comparison.symm

theorem subdivision_apply (x : Limit 𝕜 G (Nerve G) j) :
    subdivision x = induced 𝕜 j bary x := by
  apply Telescope.comparison.injective
  rw [subdivision,AddEquiv.trans_apply,AddEquiv.apply_symm_apply,
    AddEquiv.trans_apply,Telescope.natural]
  rfl

theorem evaluate_induced {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] [Nonempty X] [Nonempty Y]
    (u : OrHom.Arrow G X Y) (x : Limit 𝕜 G X j) :
    evaluate 𝕜 G Y j (induced 𝕜 j u x) = evaluate 𝕜 G X j x := by
  rw [evaluate_collapse,evaluate_collapse]
  apply congrArg pointEquivalence
  apply Telescope.comparison.injective
  rw [Telescope.natural,Telescope.natural,Telescope.natural]
  exact DFunLike.congr_fun (OrHom.Arrow.map_comp (𝕜:=𝕜) (j:=j) (collapse G Y) u).symm _

theorem nerve_agrees (x : Limit 𝕜 G (Nerve G) j) :
    evaluate 𝕜 G (Nerve G) j x = assembly 𝕜 G j (subdivision x) := by
  rw [assembly,subdivision_apply,evaluate_induced]

theorem nerve_bijective_of_assembly (h : Function.Bijective (assembly 𝕜 G j)) :
    Function.Bijective (evaluate 𝕜 G (Nerve G) j) := by
  rw [show ⇑(evaluate 𝕜 G (Nerve G) j) = assembly 𝕜 G j ∘ subdivision from funext nerve_agrees]
  exact h.comp subdivision.bijective

end Bost.TopK
