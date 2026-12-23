module

public import Bost.Spec.Universal

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

variable [Center X] [BottData 𝕜]

open scoped Classical
variable {j : ℤ}

def canonical (j : ℤ) : SpectrumCocone 𝕜 G X j (StablePi 𝕜 G X j) where
  atLevel a := {
    value := fun p => incl (a+1) (includePi p)
    mul := fun p q => by rw [include_mul,map_add]
    right := by
      intro ι κ _ _ _ _ p
      exact congrArg (incl (a+1)) (stageCocone.right (κ := κ) p)
    left := by
      intro ι κ _ _ _ _ p
      exact congrArg (incl (a+1)) (stageCocone.left (ι := ι) p) }
  susp := by
    intro a ι _ _ p
    change incl (a+2) (Stage.ofLoop (suspend p)).cls = incl (a+1) (Stage.ofLoop p).cls
    rw [← Stage.shift_loop]
    exact incl_step (a+1) (Stage.ofLoop p).cls

theorem isColimit {A : Type*} [AddCommGroup A] (c : SpectrumCocone 𝕜 G X j A) :
    ∃! f : StablePi 𝕜 G X j →+ A,
      ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
        (p : PiN 𝕜 G X ι (axis 𝕜 j (a+1))),
        f (((canonical j).atLevel a).value p) = (c.atLevel a).value p :=
  ⟨c.lift,fun a _ _ _ p => c.lift_apply a p,fun f hf => c.unique f hf⟩

theorem stable_ext {A : Type*} [AddCommGroup A] {f g : StablePi 𝕜 G X j →+ A}
    (h : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
        (p : Loops 𝕜 G X ι (axis 𝕜 j (a+1))),
        f (incl (a+1) (Stage.ofLoop p).cls) = g (incl (a+1) (Stage.ofLoop p).cls)) : f = g := by
  apply AddCommGroup.DirectLimit.hom_ext
  intro a
  have he : f.comp (incl (a+1)) = g.comp (incl (a+1)) :=
    Stage.hom_ext_loop (h a)
  apply AddMonoidHom.ext
  intro x
  change f (incl a x) = g (incl a x)
  rw [← incl_step a x]
  exact DFunLike.congr_fun he (step j a x)

end Bost.Spec
