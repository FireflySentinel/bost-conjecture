module

public import Bost.Analytic.HilbertModuleProjectionRange
public import Bost.Analytic.KasparovCycle

@[expose] public section

noncomputable section
open Set

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] (M : HilbertModule ℂ B) (P : M.adjointable)

theorem fixedHilbertModule_countablyGenerated (hIdem : P*P=P) (hM : M.CountablyGenerated) :
    (M.fixedHilbertModule P).CountablyGenerated := by
  obtain ⟨x,hx⟩ := hM
  let N := M.fixedHilbertModule P
  let p := M.projectToFixed P hIdem
  let s : Submodule ℂ M.V := Submodule.span ℂ {v | ∃ n b, M.right b (x n)=v}
  let t : Submodule ℂ N.V := Submodule.span ℂ {v | ∃ n b, N.right b (p (x n))=v}
  have hR (b : B) (v : M.V) : p (M.right b v)=N.right b (p v) :=
    Subtype.ext ((M.isAdjoint_star P).rightLinear v b)
  have hSpan : (s : Set M.V) ⊆ p ⁻¹' (t : Set N.V) := by
    change s ≤ t.comap p.toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨n,b,rfl⟩
    change p (M.right b (x n)) ∈ t
    rw [hR]
    exact Submodule.subset_span ⟨n,b,rfl⟩
  refine ⟨fun n => p (x n),?_⟩
  intro v
  obtain ⟨y,rfl⟩ := M.projectToFixed_surjective P hIdem v
  exact closure_minimal (hSpan.trans (Set.preimage_mono subset_closure))
    (isClosed_closure.preimage p.continuous) (hx y)

end Bost.Analytic.HilbertModule
