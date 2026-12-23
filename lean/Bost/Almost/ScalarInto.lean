module

public import Bost.Lafforgue.Banach.TensorEval

@[expose] public section

noncomputable section

open scoped TensorProduct
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

section ScalarInto

variable {N V Z : Type*} [NonUnitalNormedRing N] [NormedSpace ℂ N]
  [IsScalarTower ℂ N N] [SMulCommClass ℂ N N]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
  (ρ : ℂ →L[ℂ] V →L[ℂ] V)

local notation "D" => CoeffData.scalar N

def scalarInto (F : V →L[ℂ] N →L[ℂ] Z) (hF : ∀ v n, ‖F v n‖ ≤ ‖v‖ * ‖n‖) :
    (D).Side ρ →L[ℂ] Z :=
  semiInto ((D).sideNorm ρ) (TensorProduct.lift ((ContinuousLinearMap.coeLM ℂ).comp F.toLinearMap)) 1
    (fun z => by
      rw [(D).sideNorm_of_bot ρ (scalar_sideK_bot ρ)]
      exact projNorm_bound (normSeminorm ℂ Z) _ zero_le_one
        (fun v n => by rw [one_mul]; exact hF v n) z)

@[simp] theorem scalarInto_tm (F : V →L[ℂ] N →L[ℂ] Z) (hF : ∀ v n, ‖F v n‖ ≤ ‖v‖ * ‖n‖)
    (v : V) (n : N) : scalarInto ρ F hF ((D).sideTm ρ v n) = F v n :=
  semiInto_emb _ _ _ _ _

theorem scalarInto_intertwine (F : V →L[ℂ] N →L[ℂ] Z) (hF : ∀ v n, ‖F v n‖ ≤ ‖v‖ * ‖n‖)
    (S : commSub ρ ρ) (T : N →L[ℂ] N) (U : Z →L[ℂ] Z)
    (h : ∀ v n, F (S.val v) (T n) = U (F v n))
    (z : (D).Side ρ) : scalarInto ρ F hF ((D).sideMap ρ ρ S T z) = U (scalarInto ρ F hF z) := by
  have he : (scalarInto ρ F hF).comp ((D).sideMap ρ ρ S T) = U.comp (scalarInto ρ F hF) := by
    apply (D).side_ext ρ
    intro v n
    simp only [ContinuousLinearMap.comp_apply, CoeffData.sideMap_tm, scalarInto_tm, h]
  exact DFunLike.congr_fun he z

theorem scalarInto_coeff (F : V →L[ℂ] N →L[ℂ] Z) (hF : ∀ v n, ‖F v n‖ ≤ ‖v‖ * ‖n‖)
    (μ : N →L[ℂ] N →L[ℂ] N) (hρ : ∀ v, ρ (D).e v = v) (hμ : ∀ m, ‖μ m‖ ≤ ‖m‖)
    (a : N) (U : Z →L[ℂ] Z) (h : ∀ v n, F v (μ a n) = U (F v n)) (z : (D).Side ρ) :
    scalarInto ρ F hF ((D).sideAct ρ μ hρ hμ a z) = U (scalarInto ρ F hF z) := by
  have he : (scalarInto ρ F hF).comp ((D).sideAct ρ μ hρ hμ a) = U.comp (scalarInto ρ F hF) := by
    apply (D).side_ext ρ
    intro v n
    have ha := CoeffData.sideAct_tm (D) ρ μ hρ hμ (1 : ℂ) a v n
    rw [show (D).ι 1 a = a from one_smul ℂ a] at ha
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ha, scalarInto_tm, scalarInto_tm]
    exact (congrArg (fun v' : V => F v' (μ a n)) (hρ v)).trans (h v n)
  exact DFunLike.congr_fun he z

end ScalarInto

end Bost.Lafforgue
