module

public import Bost.KK.Descent.Factorization.CycleGraphActual
public import Bost.KK.Uniqueness.Homotopy
public import Bost.KK.Descent.Factorization.ComparisonLeftProduct

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace Bost.Criterion.Universal

open KK Statement Analytic KK.Factorization

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X' Y : Obj.{u} 𝕜 G} (c : X'.Cycle Y)

local instance normalizationCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

def normalizedCycle : X'.Cycle Y := addEvenStandard (Uniqueness.saCycle c)

theorem normalizedCycle_SA : Uniqueness.IsSA (normalizedCycle c) :=
  addEvenStandard_SA _ (Uniqueness.saCycle_isSA c)

def normalizedEvenStandard : EvenStandard (normalizedCycle c) :=
  addedEvenStandard (Uniqueness.saCycle c)

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem cls_normalizedCycle : cls (normalizedCycle c)=cls c := by
  rw [normalizedCycle,addEvenStandard_class]
  exact (Quotient.sound (Relation.EqvGen.rel _ _ ⟨Uniqueness.saOperatorHomotopy c⟩)).symm

end Bost.Criterion.Universal
