module

public import Bost.Amenable.Asymptotic.CentralUniqueness
public import Bost.Amenable.Asymptotic.QuasicentralExistence

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

open Analytic Statement

variable {G J M A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [NonUnitalCStarAlgebra J] [SeparableSpace J] [CStarAlgebra M] [NonUnitalCStarAlgebra A]

theorem IsCentralMorphism.eqvGen_of_lifts {αJ : IsometricAction ℂ G J} [αJ.StronglyContinuous]
    {αA : IsometricAction ℂ G A} (αM : IsometricAction ℂ G M) [αM.PreservesStar]
    (ι : J →⋆ₙₐ[ℂ] M) (hι : Function.Injective ι)
    (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    (hιg : ∀ g k, ι (αJ g k) = αM g (ι k)) {s₁ s₂ : A → M}
    (hsc₁ : ∀ a, Continuous fun g : G => αM g (s₁ a))
    (hsc₂ : ∀ a, Continuous fun g : G => αM g (s₂ a))
    (hmul₁ : ∀ a b, s₁ (a * b) - s₁ a * s₁ b ∈ range ι)
    (hmul₂ : ∀ a b, s₂ (a * b) - s₂ a * s₂ b ∈ range ι)
    (hadd₁ : ∀ a b, s₁ (a + b) - (s₁ a + s₁ b) ∈ range ι)
    (hadd₂ : ∀ a b, s₂ (a + b) - (s₂ a + s₂ b) ∈ range ι)
    (hsmul₁ : ∀ (c : ℂ) a, s₁ (c • a) - c • s₁ a ∈ range ι)
    (hsmul₂ : ∀ (c : ℂ) a, s₂ (c • a) - c • s₂ a ∈ range ι)
    (hstar₁ : ∀ a, s₁ (star a) - star (s₁ a) ∈ range ι)
    (hstar₂ : ∀ a, s₂ (star a) - star (s₂ a) ∈ range ι)
    (hsg₁ : ∀ g a, αM g (s₁ a) - s₁ (αA g a) ∈ range ι)
    (hsg₂ : ∀ g a, αM g (s₂ a) - s₂ (αA g a) ∈ range ι)
    (hd : ∀ a, s₁ a - s₂ a ∈ range ι) (hS : IsSeparable (range s₁ ∪ range s₂))
    (w₁ : QuasicentralUnit αJ ι (range s₁)) (w₂ : QuasicentralUnit αJ ι (range s₂))
    {φ ψ : AsymptoticMorphism (suspensionAction αA 1) αJ}
    (hφ : IsCentralMorphism ι w₁.unit s₁ φ) (hψ : IsCentralMorphism ι w₂.unit s₂ ψ) :
    Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) φ ψ := by
  obtain ⟨v⟩ := exists_quasicentralUnit αJ αM ι hι hideal hιg (range s₁ ∪ range s₂) hS (by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact hsc₁ a
    · exact hsc₂ a)
  let v₁ := v.restrict (S := range s₁) subset_union_left
  let v₂ := v.restrict (S := range s₂) subset_union_right
  obtain ⟨φ₁, hφ₁⟩ := exists_centralAsymptoticMorphism αJ αM ι hι hideal hιg s₁ hsc₁ hmul₁
    hadd₁ hsmul₁ hstar₁ αA hsg₁ v₁
  obtain ⟨φ₂, hφ₂⟩ := exists_centralAsymptoticMorphism αJ αM ι hι hideal hιg s₂ hsc₂ hmul₂
    hadd₂ hsmul₂ hstar₂ αA hsg₂ v₂
  have e₁ : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) φ φ₁ :=
    IsCentralMorphism.eqvGen_of_units αM hι hideal hιg hsc₁ hmul₁ hadd₁ hsmul₁ hstar₁ hsg₁
      w₁ v₁ hφ hφ₁
  have e₂ : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) φ₁ φ₂ :=
    .rel _ _ (IsCentralMorphism.nonempty_homotopy (u := v.unit) (u' := v.unit) hι hφ₁ hφ₂
      fun f a => tendsto_cfc_mul_section_sub hι v a (hd a) f)
  have e₃ : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) φ₂ ψ :=
    IsCentralMorphism.eqvGen_of_units αM hι hideal hιg hsc₂ hmul₂ hadd₂ hsmul₂ hstar₂ hsg₂
      v₂ w₂ hφ₂ hψ
  exact e₁.trans _ _ _ (e₂.trans _ _ _ e₃)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [SeparableSpace J] in
theorem IsCentralMorphism.nonempty_homotopy_of_sub_mem {αJ : IsometricAction ℂ G J}
    {αA : IsometricAction ℂ G A} {ι : J →⋆ₙₐ[ℂ] M} (hι : Function.Injective ι) {S : Set M}
    (u : QuasicentralUnit αJ ι S) {u' : Set.Ici (1 : ℝ) → J} (hu : u' = u.unit) {s s' : A → M}
    {φ ψ : AsymptoticMorphism (suspensionAction αA 1) αJ} (hφ : IsCentralMorphism ι u' s φ)
    (hψ : IsCentralMorphism ι u.unit s' ψ) (hd : ∀ a, s a - s' a ∈ range ι) :
    Nonempty (Homotopy φ ψ) := by
  subst hu
  exact IsCentralMorphism.nonempty_homotopy hι hφ hψ fun f a =>
    tendsto_cfc_mul_section_sub hι u a (hd a) f

end Bost.Asymptotic
