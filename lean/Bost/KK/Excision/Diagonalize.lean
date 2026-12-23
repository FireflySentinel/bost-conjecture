module

public import Bost.KK.Excision.Perturbed

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory
open scoped CStarAlgebra Matrix.Norms.L2Operator

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem diagonal_admissible :
    E.pulled.toKasparovCycle.admissibleOperator E.diagonalOperator :=
  local_admissible_target E.pulled E.diagonalOperator E.pulled_star E.diagonalOperator_star
    E.diagonalOperator_odd E.diagonal_local E.diagonalOperator_invariant E.pulled_invariant

def diagonalCycle : J.Cycle (J.suspN 8) :=
  invariantOp E.pulled E.diagonalOperator E.diagonal_admissible E.diagonalOperator_invariant

theorem comp_rho_diagonal : ofHom E.coneInclusion ≫ E.rho = cls E.diagonalCycle :=
  E.ofHom_comp_rho.trans (cls_eq_of_local E.pulled E.diagonalOperator E.pulled_star
    E.diagonalOperator_star E.diagonalOperator_odd E.diagonal_local E.diagonalOperator_invariant
    E.pulled_invariant)

end Bost.KK.Excision.SemiSplit
