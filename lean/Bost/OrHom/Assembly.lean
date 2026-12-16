import Bost.OrHom.Terminal
import Bost.OrHom.Equiv
import Bost.OrHom.Homotopy

/-! # Assembly induced by the unique equivariant map to a point -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.OrHom
open Spec Strict
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}

open Proper

def collapse (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X] :
    Arrow G X Pt := ⟨fun _ => default,continuous_const,fun _ _ => rfl⟩

omit [Fintype N] in
theorem collapse_loop (p : OrbitLoop 𝕜 G (EFin G) ι N) :
    erase ((collapse G (EFin G)).loop p) = collapseC (markC p) :=
  GenLoop.ext _ _ fun x => (point_induced (p x)).symm

theorem commutes :
    terminalEquiv.toAddMonoidHom.comp ((collapse G (EFin G)).map 𝕜 j) =
      (Strict.assembly 𝕜 G j).comp normEquiv.toAddMonoidHom := by
  apply hom_ext_loop
  intro a ι _ _ p
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.coe_toAddMonoidHom,Arrow.map_loop,terminalEquiv_level,normEquiv_level,
    Strict.assembly_loop,collapse_loop]

def comparison : H 𝕜 G (Simplex G) j ≃+ GroupAt 𝕜 G j := weakEquiv.trans normEquiv

theorem collapse_factors :
    (collapse G (Simplex G)).map 𝕜 j =
    ((collapse G (EFin G)).map 𝕜 j).comp (includeSimplex.map 𝕜 j) := by
  rw [← Arrow.map_comp]
  rfl

def assembly (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) :
    H 𝕜 G (Simplex G) j →+ StablePi 𝕜 G Pt j :=
  terminalEquiv.toAddMonoidHom.comp ((collapse G (Simplex G)).map 𝕜 j)

theorem assembly_agrees (x : H 𝕜 G (Simplex G) j) :
    assembly 𝕜 G j x = Strict.assembly 𝕜 G j (comparison x) := by
  rw [assembly,collapse_factors,← AddMonoidHom.comp_assoc,commutes]
  rfl

theorem assembly_bijective_of_strict (h : Function.Bijective (Strict.assembly 𝕜 G j)) :
    Function.Bijective (assembly 𝕜 G j) := by
  rw [show ⇑(assembly 𝕜 G j) = Strict.assembly 𝕜 G j ∘ comparison from funext assembly_agrees]
  exact h.comp comparison.bijective

theorem collapse_bijective_of_assembly (h : Function.Bijective (assembly 𝕜 G j)) :
    Function.Bijective ((collapse G (Simplex G)).map 𝕜 j) := by
  let e := terminalEquiv (𝕜:=𝕜) (G:=G) (j:=j)
  have he : ⇑((collapse G (Simplex G)).map 𝕜 j) = e.symm ∘ (assembly 𝕜 G j) :=
    funext fun x => (e.symm_apply_apply _).symm
  rw [he]
  exact e.symm.bijective.comp h

end Bost.OrHom
