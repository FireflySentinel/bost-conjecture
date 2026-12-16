import Bost.Strict.Colimit
import Bost.Strict.Terminal

/-!
# Assembly for the single-orbit coend

A point in a level is a weight on a transitive G-set and a controlled
idempotent on that set, modulo the coend relations and unused coordinates.
The positive-dimensional homotopy groups stabilize under block inclusions,
permutations and real or complex Bott suspension.
-/
noncomputable section
namespace Bost.Strict
open Spec

section
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {j : ℤ}
    {ι : Type} [Fintype ι] [DecidableEq ι]

def additiveComparison : GroupAt 𝕜 G j ≃+ Spec.Homology 𝕜 G j :=
  equivalence.trans Spec.Homology.equivalence.symm

theorem additiveComparison_commutes (x : GroupAt 𝕜 G j) :
    Spec.orbitAssembly 𝕜 G j (additiveComparison x) = assembly 𝕜 G j x := by
  simp only [Spec.orbitAssembly,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    additiveComparison,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  rfl

theorem assembly_induced (a : ℕ) (p : CLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
    assembly 𝕜 G j (inC a (cmark p)) =
      incl (a+1) (Stage.ofLoop (post (fun x => pointEquiv (toPoint x))
        (point_cont.congr fun _ => point_induced _)
        ((point_induced unitC).symm.trans point_unit) p)).cls := by
  rw [assembly_loop]
  have he : collapseC p = post (fun x => pointEquiv (toPoint x))
      (point_cont.congr fun _ => point_induced _)
      ((point_induced unitC).symm.trans point_unit) p :=
    GenLoop.ext _ _ fun x => point_induced (p x)
  rw [he]
end

theorem assembly_bijective_of_transfer (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    (G : Type*) [Group G] (hT : ∀ (H : Subgroup G) (L : WordLen H), TransferStatement L) (j : ℤ) :
    Function.Bijective (assembly 𝕜 G j) :=
  (Spec.assembly_bijective_of_transfer 𝕜 G hT j).comp equivalence.bijective

theorem bost_of_transfer (G : Type*) [Group G]
    (hT : ∀ (H : Subgroup G) (L : WordLen H), TransferStatement L) (j : ℤ) :
    Function.Bijective (assembly ℂ G j) ∧ Function.Bijective (assembly ℝ G j) :=
  ⟨assembly_bijective_of_transfer ℂ G hT j,assembly_bijective_of_transfer ℝ G hT j⟩

end Bost.Strict
