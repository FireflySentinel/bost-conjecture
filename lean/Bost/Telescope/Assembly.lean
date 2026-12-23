module

public import Bost.Telescope.Natural
public import Bost.OrHom.Assembly
public import Bost.BottInst

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
open GenLoop
variable {A : Type*} [AddCommGroup A]
variable [NeZero (BottData.d 𝕜)]

variable (𝕜 G j) in
def assembly : Limit 𝕜 G (Proper.Simplex G) j →+ Limit 𝕜 G Pt j :=
  induced 𝕜 j (OrHom.collapse G (Proper.Simplex G))

theorem assembly_enter (a : ℕ) (p : CubeAt 𝕜 G (Proper.Simplex G) j a) :
    assembly 𝕜 G j (enter a p) = enter a ((OrHom.collapse G (Proper.Simplex G)).loop p) :=
  induced_enter _ _ _

variable [NeZero (BottData.c 𝕜)]

def atPoint : Limit 𝕜 G Pt j ≃+ StablePi 𝕜 G Pt j :=
  comparison.trans OrHom.terminalEquiv

theorem commutes (x : Limit 𝕜 G (Proper.Simplex G) j) :
    atPoint (assembly 𝕜 G j x) = OrHom.assembly 𝕜 G j (comparison x) :=
  congrArg OrHom.terminalEquiv (natural (OrHom.collapse G (Proper.Simplex G)) x)

theorem assembly_bijective_of_assembly (h : Function.Bijective (OrHom.assembly 𝕜 G j)) :
    Function.Bijective (assembly 𝕜 G j) := by
  let e := atPoint (𝕜:=𝕜) (G:=G) (j:=j)
  have he : ⇑(assembly 𝕜 G j) = e.symm ∘ (OrHom.assembly 𝕜 G j) ∘ comparison :=
    funext fun x => by
      change _ = e.symm (OrHom.assembly 𝕜 G j (comparison x))
      rw [← commutes]
      exact (e.symm_apply_apply _).symm
  rw [he]
  exact e.symm.bijective.comp (h.comp comparison.bijective)

end Bost.Telescope
