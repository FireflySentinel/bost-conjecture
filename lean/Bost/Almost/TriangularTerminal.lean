module

public import Bost.Almost.TriangularEndpoint
public import Bost.Almost.TriangularComplexAlgebra

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {L : ContinuousLength G}

variable (x : BanachCycle.{u} (IsometricAction.trivial : IsometricAction ℂ G ℂ)
    (IsometricAction.trivial : IsometricAction ℂ G ℂ) L)
    (hL : ∀ a y, x.E.left a y = a • y) (hR : ∀ a y, x.E.right a y = a • y)
    (hSL : ∀ (a : ℂ) y, x.cov.left a y = a • y) (hSR : ∀ (a : ℂ) y, x.cov.right.representation a y = a • y)
    (P Γ F : x.E.moduleOperatorAlgebra) (hP : P*P = P)
    (hA : ∀ g, (1-P)*actionPairHom x.E hL hR x.cov.group g*P = 0)
    (hΓsq : Γ*Γ = 1) (hFsq : F*F = 1) (hodd : Γ*F = -(F*Γ))
    (hΓp : P*Γ = Γ*P) (hΓa : ∀ g, actionPairHom x.E hL hR x.cov.group g*Γ = Γ*actionPairHom x.E hL hR x.cov.group g)
    (hP' : ∀ g, x.cov.group.translate g (x.E.operatorComponents P)-x.E.operatorComponents P ∈ x.E.compactOperators)
    (hF' : ∀ g, x.cov.group.translate g (x.E.operatorComponents F)-x.E.operatorComponents F ∈ x.E.compactOperators)
    (hPc : Continuous fun g => x.cov.group.translate g (x.E.operatorComponents P)-x.E.operatorComponents P)
    (hFc : Continuous fun g => x.cov.group.translate g (x.E.operatorComponents F)-x.E.operatorComponents F)
    (hΓ : x.E.operatorComponents Γ = x.grading) (hF : x.E.operatorComponents F = x.op)

local notation "U" => x.cov.group

local notation "Y" => triangularFiberCycle x.E hL hR U P Γ F hP hA hΓsq hFsq hodd hΓp hΓa hP' hF' hPc hFc

include hL hR hSL hSR hP hA hΓsq hFsq hodd hΓp hΓa hP' hF' hPc hFc hΓ hF in
theorem triangularClass_zero
    (hInv : ∀ g, triangularConjugate x.E hL hR U P F g 0 = x.E.operatorComponents F) :
    x.toKK = (BanachCycle.zero _ _ L).toKK := by
  have hIso : x.Iso (Y 1) := triangularFiber_one_iso x hL hR hSL hSR P Γ F hP hA hΓsq hFsq hodd hΓp hΓa hP' hF' hPc hFc hΓ hF
  have hPath : BanachHomotopy (Y 0) (Y 1) := triangularHomotopy x.E hL hR U P Γ F hP hA hΓsq hFsq hodd hΓp hΓa hP' hF' hPc hFc
  have hDeg : (Y 0).Degenerate := triangularFiber_degenerate x.E hL hR U P Γ F hP hA hΓsq hFsq hodd hΓp hΓa hP' hF' hPc hFc 0 hInv
  exact (BanachCycle.toKK_eq_of_iso hIso).trans ((BanachCycle.toKK_eq_of_homotopy hPath).symm.trans hDeg.toKK_eq_zero)

end Bost.Lafforgue
