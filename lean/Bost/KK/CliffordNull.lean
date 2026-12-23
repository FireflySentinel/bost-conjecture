module

public import Bost.KK.Category
public import Bost.KK.Group.Inverse

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace

namespace Bost.KK

open Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

theorem cls_eq_zero_of_anticommuting_symmetry (c : X.Cycle Y) (S : c.E.hilbert.adjointable)
    (hOdd : c.grading * S = -(S * c.grading)) (hSelf : IsSelfAdjoint S) (hSq : S * S = 1)
    (hComm : ∀ a, S.val * c.representation a = c.representation a * S.val)
    (hEq : ∀ g, c.E.translateMap g S.val = S.val) (hAnti : c.operator * S + S * c.operator = 0) :
    cls c = 0 := by
  have : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
  obtain ⟨d, ⟨h⟩, hd⟩ := Group.exists_rotationHomotopy c S hOdd hSelf hSq hComm hEq hAnti
  have h₁ : cls c = cls d := Quotient.sound (Relation.EqvGen.rel _ _ ⟨h⟩)
  have h₀ : cls d = 0 := Quotient.sound (Relation.EqvGen.rel _ _ ⟨Group.degenerateHomotopy d hd⟩)
  exact h₁.trans h₀

end Bost.KK
