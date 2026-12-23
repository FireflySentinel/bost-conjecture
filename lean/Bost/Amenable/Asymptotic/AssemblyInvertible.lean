module

public import Bost.Amenable.Asymptotic.OddKK
public import Bost.KK.Suspension
public import Bost.KK.External.TensorObject

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace CategoryTheory
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B : Obj.{u} ℂ G}

theorem exists_retract_of_isIso_product (x : OddCycle (Obj.unit (G := G) : Obj.{u} ℂ G) A)
    (y : OddCycle A B)
    (h : IsIso (oddClass (Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) A) x) ≫
      KK.suspClasses (oddClass (Quotient.mk (oddHomotopySetoid A B) y)))) :
    ∃ b : (Obj.unit (G := G) : Obj.{u} ℂ G) ⟶ A.susp,
      ∃ d : A.susp ⟶ (Obj.unit (G := G) : Obj.{u} ℂ G), b ≫ d = 𝟙 _ := by
  refine ⟨oddClass (Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) A) x),
    KK.suspClasses (oddClass (Quotient.mk (oddHomotopySetoid A B) y)) ≫
      inv (oddClass (Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) A) x) ≫
        KK.suspClasses (oddClass (Quotient.mk (oddHomotopySetoid A B) y))), ?_⟩
  rw [← Category.assoc, IsIso.hom_inv_id]

end Bost.Asymptotic
