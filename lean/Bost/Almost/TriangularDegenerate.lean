module

public import Bost.Almost.TriangularCycle

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}

variable (E : BanachPair ℂ ℂ)
    (hL : ∀ a x, E.left a x = a • x) (hR : ∀ a x, E.right a x = a • x)
    (U : WeightedBanachPairAction L E (IsometricAction.trivial : IsometricAction ℂ G ℂ).toMonoidHom)
    (P Γ F : E.moduleOperatorAlgebra) (hP : P*P = P)
    (hA : ∀ g, (1-P)*actionPairHom E hL hR U g*P = 0)
    (hΓsq : Γ*Γ = 1) (hFsq : F*F = 1) (hodd : Γ*F = -(F*Γ))
    (hΓp : P*Γ = Γ*P) (hΓa : ∀ g, actionPairHom E hL hR U g*Γ = Γ*actionPairHom E hL hR U g)
    (hP' : ∀ g, U.translate g (E.operatorComponents P)-E.operatorComponents P ∈ E.compactOperators)
    (hF' : ∀ g, U.translate g (E.operatorComponents F)-E.operatorComponents F ∈ E.compactOperators)
    (hPc : Continuous fun g => U.translate g (E.operatorComponents P)-E.operatorComponents P)
    (hFc : Continuous fun g => U.translate g (E.operatorComponents F)-E.operatorComponents F)

local notation "Ψ" => triangularFiberOp E hL hR U P hP hA
local notation "𝓜" => triangularFiberPair E hL hR U P hP hA
local notation "𝓤" => triangularFiberCovariance E hL hR U P hP hA

theorem triangularFiber_degenerate (t : I)
    (hInv : ∀ g, triangularConjugate E hL hR U P F g ((t : ℝ) : ℂ) = E.operatorComponents F) :
    (triangularFiberCycle E hL hR U P Γ F hP hA hΓsq hFsq hodd hΓp hΓa hP' hF' hPc hFc t).Degenerate where
  commute a := by
    change composeOperator _ (a • operatorId (𝓜 t)) = composeOperator (a • operatorId (𝓜 t)) _
    rw [compose_smul_left,compose_smul_right,compose_id_left,compose_id_right]
  square a := by
    change composeOperator (composeOperator ((Ψ t) (E.operatorComponents F)) ((Ψ t) (E.operatorComponents F))-operatorId (𝓜 t)) _ = 0
    rw [transported_square E (𝓜 t) (Ψ t) (triangularFiberOp_compose E hL hR U P hP hA t)
      (triangularFiberOp_id E hL hR U P hP hA t) F hFsq,sub_self,compose_zero_left]
  invariant g a := by
    change composeOperator ((𝓤 t).group.translate g ((Ψ t) (E.operatorComponents F))-(Ψ t) (E.operatorComponents F)) _ = 0
    rw [triangularFiberOp_translate,hInv,sub_self,compose_zero_left]


end Bost.Lafforgue
