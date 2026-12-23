module

public import Bost.Amenable.HigsonKasparovComparison

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

namespace FockSpace

attribute [local irreducible] monomial

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : Submodule ℝ H} {h : D →ₗ[ℝ] H} {ι : Type*}

def topMode (p : Mode D) : Mode (⊤ : Submodule ℝ H) :=
  ⟨p.bosons,p.fermions,fun i => ⟨(p.boson i : H),trivial⟩,fun i => ⟨(p.fermion i : H),trivial⟩⟩

theorem actMap_top (A : H →ₗ[ℝ] H) (c : Mode D →₀ ℂ) :
    actMap D (A ∘ₗ D.subtype) c=
      actMap ⊤ (A ∘ₗ (⊤ : Submodule ℝ H).subtype) (Finsupp.mapDomain topMode c) := by
  rw [actMap,actMap,Finsupp.linearCombination_mapDomain]
  rfl

end FockSpace

end Bost.Amenable.HigsonKasparov
