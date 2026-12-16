import Bost.OrHom.Assembly
import Bost.Proper.Classifying

/-! # Assembly for the realization of the poset of nonempty finite subsets -/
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

open Proper Proper.Flag

/-- The vertex {1} of the nerve. -/
instance : Nonempty (Nerve G) :=
  ⟨glue ⟨⟨{{1}},fun F hF => by rw [Finset.mem_singleton.mp hF]; exact Finset.singleton_nonempty 1,
    fun A hA B hB => Or.inl (by rw [Finset.mem_singleton.mp hA,Finset.mem_singleton.mp hB])⟩,
    ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩⟩⟩

def bary : Arrow G (Nerve G) (Simplex G) :=
  ⟨realization,realization.continuous,realization_smul⟩

def flag : Arrow G (Simplex G) (Nerve G) :=
  ⟨realization.symm,realization.symm.continuous,symm_smul⟩

theorem bary_flag : bary.comp flag = Arrow.ident G (Simplex G) :=
  Arrow.ext fun x => realization.apply_symm_apply x

theorem flag_bary : flag.comp bary = Arrow.ident G (Nerve G) :=
  Arrow.ext fun x => realization.symm_apply_apply x

def subdivision : H 𝕜 G (Nerve G) j ≃+ H 𝕜 G (Simplex G) j where
  toFun := bary.map 𝕜 j
  invFun := flag.map 𝕜 j
  left_inv x := by
    change ((flag.map 𝕜 j).comp (bary.map 𝕜 j)) x = x
    rw [← Arrow.map_comp,flag_bary,Arrow.map_id,AddMonoidHom.id_apply]
  right_inv x := by
    change ((bary.map 𝕜 j).comp (flag.map 𝕜 j)) x = x
    rw [← Arrow.map_comp,bary_flag,Arrow.map_id,AddMonoidHom.id_apply]
  map_add' := _root_.map_add _

theorem bary_collapse :
    (collapse G (Nerve G)).map 𝕜 j =
      ((collapse G (Simplex G)).map 𝕜 j).comp (bary.map 𝕜 j) := by
  rw [← Arrow.map_comp]
  rfl

def nerveAssembly (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) :
    H 𝕜 G (Nerve G) j →+ StablePi 𝕜 G Pt j :=
  terminalEquiv.toAddMonoidHom.comp ((collapse G (Nerve G)).map 𝕜 j)

theorem nerveAssembly_agrees (x : H 𝕜 G (Nerve G) j) :
    nerveAssembly 𝕜 G j x = assembly 𝕜 G j (subdivision x) := by
  rw [nerveAssembly,bary_collapse]
  rfl

theorem nerveAssembly_bijective_of_assembly (h : Function.Bijective (assembly 𝕜 G j)) :
    Function.Bijective (nerveAssembly 𝕜 G j) := by
  rw [show ⇑(nerveAssembly 𝕜 G j) = assembly 𝕜 G j ∘ subdivision from funext nerveAssembly_agrees]
  exact h.comp subdivision.bijective

end Bost.OrHom
