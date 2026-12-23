module

public import Bost.Almost.TriangularTerminal

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  (x : BanachCycle.{u} (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) L)
  (hL : ∀ a y, x.E.left a y = a • y) (hR : ∀ a y, x.E.right a y = a • y)
  (hSL : ∀ (a : ℂ) y, x.cov.left a y = a • y) (hSR : ∀ (a : ℂ) y, x.cov.right.representation a y = a • y)
  (d J : x.E.moduleOperatorAlgebra)
  (hd : d*d = 0) (hJ : d*J+J*d = 1)
  (hdinv : ∀ g, x.cov.group.translate g (x.E.operatorComponents d) = x.E.operatorComponents d)
  (hJc : ∀ g, x.cov.group.translate g (x.E.operatorComponents J)-x.E.operatorComponents J ∈ x.E.compactOperators)
  (hJcont : Continuous fun g => x.cov.group.translate g (x.E.operatorComponents J)-x.E.operatorComponents J)
  (hF : x.E.operatorComponents (d+J*d*J) = x.op)
  (hFsq : composeOperator x.op x.op = operatorId x.E)

local notation "U" => x.cov.group
local notation "A" => actionPairHom x.E hL hR x.cov.group
local notation "P" => d*J
local notation "Γ" => x.E.moduleOperator x.grading x.grading_module
local notation "F" => d+J*d*J

variable (hΓd : x.E.moduleOperator x.grading x.grading_module*d = -(d*x.E.moduleOperator x.grading x.grading_module))
  (hΓJ : x.E.moduleOperator x.grading x.grading_module*J = -(J*x.E.moduleOperator x.grading x.grading_module))

local notation "hP" => And.left (contraction_projections hd hJ)
local notation "hA" => complex_triangular x hL hR d J hd hJ hdinv

include hL hR hSL hSR hd hJ hdinv hJc hJcont hΓd hΓJ hF hFsq in
theorem contractible_complex_zero : x.toKK = (BanachCycle.zero _ _ L).toKK :=
  triangularClass_zero x hL hR hSL hSR P Γ F hP hA
    (grading_square x) (normalized_square x d J hF hFsq) (normalized_odd x d J hF)
    (grading_commute_projection x d J hΓd hΓJ) (grading_commute_action x hL hR)
    (projection_defect_compact x d J hdinv hJc) (normalized_defect_compact x hSL hSR d J hF)
    (projection_defect_continuous x d J hdinv hJcont) (normalized_defect_continuous x hSL hSR d J hF) rfl hF
    (fun g => triangularConjugate_of_commute x.E hL hR U P hP hA F g 0
      (contractionDiagonal_commute hd hJ (differential_commute_action x hL hR d hdinv g)))

end Bost.Lafforgue
