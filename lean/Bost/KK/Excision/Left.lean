module

public import Bost.KK.Excision.Compare
public import Bost.KK.Excision.Essential
public import Bost.KK.BottCycleEssential

@[expose] public noncomputable section

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

theorem cls_diagonal_eq : cls E.diagonalCycle = cls (clifCycle (J := J)) :=
  cls_eq_of_comparison (clifCycle (J := J)) E.diagonalCycle E.comparison
    (essential_invariantOp _ _ _ _ (BottCycle.essential J))
    (invariantOp_star _ _ _ _ (frameOperator_star J (arcFrame 1)))
    (invariantOp_star _ _ _ _ E.diagonalOperator_star)
    (invariantOp_commutes _ _ _ _ E.diagonal_commutes)

end Bost.KK.Excision.SemiSplit
