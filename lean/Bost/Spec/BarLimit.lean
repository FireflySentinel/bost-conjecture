module

public import Bost.Spec.BarCocone

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open DL ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

open scoped Classical
open GenLoop
variable [BottData 𝕜] {j : ℤ} {A : Type*} [AddCommGroup A]
namespace BarCocone
def convert (c : BarCocone 𝕜 G j A) : SpectrumCocone 𝕜 G (EFin G) j A where
  atLevel a := {
    value := fun p => c.value a (barEquiv.symm p)
    mul := fun p q => by rw [bar_symm_mul,c.mul]
    right := by
      intro ι κ _ _ _ _ p
      rw [bar_write,bar_write,← c.right (κ := κ) a (writeLoop p)]
      exact congrArg (c.value a ∘ barEquiv.symm) (join_congr (read_write p).symm rfl)
    left := by
      intro ι κ _ _ _ _ p
      rw [bar_write,bar_write,← c.left (ι := ι) a (writeLoop p)]
      exact congrArg (c.value a ∘ barEquiv.symm) (join_congr rfl (read_write p).symm) }
  susp := by
    intro a ι _ _ p
    change c.value (a+1) (barMark (writeLoop (suspend p))) = c.value a (barMark (writeLoop p))
    rw [← c.susp a (writeLoop p)]
    exact congrArg (c.value (a+1) ∘ barEquiv.symm) (suspend_congr (read_write p).symm)

def standard (j : ℤ) : BarCocone 𝕜 G j (StablePi 𝕜 G (EFin G) j) where
  value := fun a {_} [_] [_] p => ((canonical j).atLevel a).value (barEquiv p)
  mul := by
    intro a ι _ _ p q
    rw [bar_mul,Cocone.mul]
  right := by
    intro a ι κ _ _ _ _ p
    rw [addRight,bar_read,read_write,bar_read,Cocone.right]
  left := by
    intro a ι κ _ _ _ _ p
    rw [addLeft,bar_read,read_write,bar_read,Cocone.left]
  susp := by
    intro a ι _ _ p
    exact (congrArg (((canonical j).atLevel (a+1)).value (ι := Next 𝕜 ι))
      (read_write (suspend (readLoop p)))).trans ((canonical j).susp a (readLoop p))

theorem standard_colimit (c : BarCocone 𝕜 G j A) :
    ∃! f : StablePi 𝕜 G (EFin G) j →+ A, ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (p : BarPi 𝕜 G ι (axis 𝕜 j (a+1))), f ((standard j).value a p) = c.value a p := by
  refine ⟨c.convert.lift,?_,?_⟩
  · intro a ι _ _ p
    refine (c.convert.lift_apply a (barEquiv p)).trans ?_
    exact congrArg (c.value a) (barEquiv.symm_apply_apply p)
  · intro f h
    refine c.convert.unique f ?_
    intro a ι _ _ p
    have e := h a (barEquiv.symm p)
    simp only [standard,Equiv.apply_symm_apply] at e
    exact e

end BarCocone
end Bost.Spec
