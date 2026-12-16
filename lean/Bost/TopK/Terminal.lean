import Bost.TopK.Evaluation
import Bost.Telescope.Later

/-! # Identification at the terminal orbit before passing to the colimit -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}

open Strict OrHom Telescope
variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {a : ℕ}

theorem point_ref : point.symm (reference (Ell1 G 𝕜) ι) = unitAt 𝕜 G Pt ι :=
  point.symm_apply_eq.mpr rfl

def atPointFamily (p : Family 𝕜 (Ell1 G 𝕜) j a) : CubeAt 𝕜 G Pt j a :=
  post point.symm point.symm.continuous point_ref p

theorem image_atPoint (p : Family 𝕜 (Ell1 G 𝕜) j a) : image (atPointFamily p) = p :=
  GenLoop.ext _ _ fun x => point.apply_symm_apply (p x)

theorem atPoint_image (p : CubeAt 𝕜 G Pt j a) : atPointFamily (image p) = p :=
  GenLoop.ext _ _ fun x => point.symm_apply_apply (p x)

theorem forgetAt_bijective (a : ℕ) : Function.Bijective (forgetAt 𝕜 G Pt j a) := by
  constructor
  · intro x y h
    obtain ⟨p,rfl⟩ := element_surj a x
    obtain ⟨q,rfl⟩ := element_surj a y
    rw [forgetAt_element,forgetAt_element,element_eq] at h
    have e : GenLoop.Homotopic (atPointFamily (image p)) (atPointFamily (image q)) :=
      post_congr point.symm point.symm.continuous point_ref h
    rw [atPoint_image,atPoint_image] at e
    exact element_hom a e
  · intro x
    obtain ⟨p,rfl⟩ := represents x
    exact ⟨Telescope.element a (atPointFamily p),by rw [forgetAt_element,image_atPoint]⟩

def pointStage (a : ℕ) : Telescope.GroupAt 𝕜 G Pt j a ≃+ Stage 𝕜 (Ell1 G 𝕜) j a :=
  AddEquiv.ofBijective _ (forgetAt_bijective a)

variable [NeZero (BottData.d 𝕜)]

def pointEquivalence : Limit 𝕜 G Pt j ≃+ K 𝕜 (Ell1 G 𝕜) j :=
  AddCommGroup.DirectLimit.congr pointStage
    (fun a b h => AddMonoidHom.ext (forgetAt_transition a b h))

theorem pointEquivalence_enter (p : CubeAt 𝕜 G Pt j a) :
    pointEquivalence (enter a p) = classOf (image p) := by
  unfold pointEquivalence enter includeAt classOf
  rw [AddCommGroup.DirectLimit.congr_apply_of]
  rfl

end Bost.TopK
