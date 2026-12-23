module

public import Bost.KK.Category
public import Bost.KK.Group.CycleEquiv

@[expose] public noncomputable section

open TopologicalSpace

namespace Bost.KK.Factorization

open Analytic Statement KK.Group

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {A B : Obj.{u} 𝕜 G}

theorem kernelCycleEquivClass {d e : A.Cycle B}
    (u : CycleEquiv d.toKasparovCycle e.toKasparovCycle) : cls d=cls e := by
  let _ : Fact (IsCStar 𝕜 B.alg.carrier) := ⟨B.admissible.2.1⟩
  exact u.mk_eq

end Bost.KK.Factorization
