import Bost.TopK.Map
import Bost.TopK.Assembly
import Bost.OrHom.Cosets

/-! # Group algebra inclusions and the coefficient group of a transitive set -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}

open Telescope Strict OrHom
variable {G H : Type*} [Group G] [Group H] {a : ℕ}

/-- Extension by zero along a group embedding as a continuous algebra map. -/
def extendGroup (𝕜 : Type) [RCLike 𝕜] (u : H →* G) (hu : Function.Injective u) :
    Ell1 H 𝕜 →A[𝕜] Ell1 G 𝕜 :=
  ⟨AlgHom.mk' (Ell1.mapDomain 𝕜 u hu) (Ell1.mapDomain_smul u hu),Ell1.continuous_mapDomain u hu⟩

/-- The inclusion of the ℓ¹ algebra of a subgroup. -/
def inclusion (𝕜 : Type) [RCLike 𝕜] (U : Subgroup G) : Ell1 U 𝕜 →A[𝕜] Ell1 G 𝕜 :=
  extendGroup 𝕜 U.subtype U.subtype_injective

omit [BottData 𝕜] in
theorem inclusion_apply (U : Subgroup G) (x : Ell1 U 𝕜) :
    inclusion 𝕜 U x = Ell1.ofSubgroup 𝕜 U x := rfl

def asLoop (p : Family 𝕜 (Ell1 G 𝕜) j a) :
    Loops 𝕜 G Pt (Width 𝕜 a) (axis 𝕜 j (a+1)) := OrHom.erase (atPointFamily p)

theorem asLoop_val (p : Family 𝕜 (Ell1 G 𝕜) j a) (x : axis 𝕜 j (a+1) → I) :
    (asLoop p x).val.2 = (p x).val :=
  congrArg (fun r : Family 𝕜 (Ell1 G 𝕜) j a => (r x).val) (image_atPoint p)

theorem asLoop_map (f : Ell1 H 𝕜 →A[𝕜] Ell1 G 𝕜) (p : Family 𝕜 (Ell1 H 𝕜) j a)
    (x : axis 𝕜 j (a+1) → I) :
    (asLoop (onFamily f p) x).val.2 = f.toAlgHom.toRingHom.mapMatrix (asLoop p x).val.2 := by
  rw [asLoop_val,onFamily_val,asLoop_val]

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

theorem toStable_classOf (p : Family 𝕜 (Ell1 G 𝕜) j a) :
    toStable (classOf p) = incl (a+1) (Spec.Stage.ofLoop (asLoop p)).cls := by
  have hp : pointEquivalence (Telescope.enter a (atPointFamily p)) = classOf p := by
    rw [pointEquivalence_enter,image_atPoint]
  rw [← hp]
  rw [toStable,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  rw [Telescope.atPoint,AddEquiv.trans_apply,Telescope.comparison_enter,OrHom.terminalEquiv_level]
  rfl

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]

theorem toStable_evaluate (x : Limit 𝕜 G X j) :
    toStable (evaluate 𝕜 G X j x) =
      OrHom.terminalEquiv ((OrHom.collapse G X).map 𝕜 j (Telescope.comparison x)) := by
  rw [evaluate_collapse]
  rw [toStable,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  rw [Telescope.atPoint,AddEquiv.trans_apply,Telescope.natural]

/-- On a homogeneous space the group is the K-theory of the subgroup algebra. -/
def cosetEquiv (U : Subgroup G) :
    Limit 𝕜 G (cosets U).T j ≃+ K 𝕜 (Ell1 U 𝕜) j :=
  (Telescope.comparison.trans (OrHom.cosetEquiv U 𝕜 j)).trans toStable.symm

end Bost.TopK
