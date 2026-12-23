module

public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace Bost.Corollaries

variable {X Y Z : Type*} {f : X → Y} {g : Y → Z} {h : X → Z}

theorem injective_iff_of_comp (hf : Function.Bijective f) (hgf : g ∘ f = h) :
    Function.Injective h ↔ Function.Injective g := by
  subst hgf
  refine ⟨fun hh y₁ y₂ hy => ?_, fun hg => hg.comp hf.1⟩
  obtain ⟨x₁, rfl⟩ := hf.2 y₁
  obtain ⟨x₂, rfl⟩ := hf.2 y₂
  exact congrArg f (hh hy)

theorem surjective_iff_of_comp (hf : Function.Bijective f) (hgf : g ∘ f = h) :
    Function.Surjective h ↔ Function.Surjective g := by
  subst hgf
  refine ⟨fun hh z => ?_, fun hg => hg.comp hf.2⟩
  obtain ⟨x, rfl⟩ := hh z
  exact ⟨f x, rfl⟩

end Bost.Corollaries
