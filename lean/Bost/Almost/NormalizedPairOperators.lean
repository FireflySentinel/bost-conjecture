module

public import Bost.Almost.NormalizedGraphPair
public import Bost.Almost.NormalizedGraphPhase
public import Bost.Almost.InterpolationOperatorContinuity

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped unitInterval InnerProductSpace

namespace Bost.Lafforgue.InterpolationSide

variable {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [Group H] [TopologicalSpace H] {L : ContinuousLength H} (D : InterpolationSide (E:=X) L)

theorem operatorAt_mul_apply (t : I) (A B : X →L[ℂ] X) (x : D.Fiber t) :
    D.operatorAt t A (D.operatorAt t B x)=D.operatorAt t (A*B) x := by
  rw [D.operatorAt_apply,D.operatorAt_apply,D.operatorAt_apply,(D.iso t).symm_apply_apply,mul_apply_eq_comp]

theorem operatorAt_one_apply (t : I) (x : D.Fiber t) : D.operatorAt t 1 x=x := by
  rw [D.operatorAt_apply,_root_.one_apply_eq_self,(D.iso t).apply_symm_apply]

end Bost.Lafforgue.InterpolationSide

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (DL DR : NormalizedGraphData (E:=E) (G:=G))
  (len : ContinuousLength G) (hproper : ∀ r : ℝ, IsCompact {g : G | len g ≤ r})
  (hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1)

local notation "P" => normalizedInterpolationPair DL DR len hproper hD
local notation "PL" => (DL.K+DL.W*(1-DL.K))
local notation "PR" => (DR.K+DR.W*(1-DR.K))
local notation "Q" t => hilbertPairWeight PL PR t

variable (A B : E →L[ℂ] E)

def normalizedFiberOperator (t : I) : (P).fieldPair.fiberPair t |>.Operator := (P).operatorAt t (Conj.map A) B

def normalizedSectionOperator : (P).fieldPair.toBanachPair.Operator :=
  (P).sectionOperator (fun _ => Conj.map A) (fun _ => B) (fun _ => continuous_const) (fun _ => continuous_const)
    (norm_nonneg (Conj.map A)) (norm_nonneg B) (fun _ => le_rfl) (fun _ => le_rfl)

theorem normalizedSectionOperator_evaluates : (P).fieldPair.Evaluates (normalizedSectionOperator DL DR len hproper hD A B)
    (normalizedFiberOperator DL DR len hproper hD A B) := (P).sectionOperator_evaluates _ _ _ _ _ _ _ _

theorem normalizedFiberOperator_apply_module (t : I) (hAB : star A*(Q t)=(Q t)*B) :
    ((P).fieldPair.fiberPair t).IsModuleOperator (normalizedFiberOperator DL DR len hproper hD A B t) := by
  apply (P).operatorAt_module
  intro x y
  change weightedHilbertPairing (Q t) (Conj.map A x) y=weightedHilbertPairing (Q t) x (B y)
  rw [weightedHilbertPairing_apply,weightedHilbertPairing_apply,Conj.ofConj_map,← A.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,← mul_apply_eq_comp,hAB]
  rfl

theorem normalizedFiberOperator_comp (C D : E →L[ℂ] E) (t : I) :
    composeOperator (normalizedFiberOperator DL DR len hproper hD A B t) (normalizedFiberOperator DL DR len hproper hD C D t) =
      normalizedFiberOperator DL DR len hproper hD (C*A) (B*D) t := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro x
    change ((P).operatorAt t (Conj.map C) D).1 (((P).operatorAt t (Conj.map A) B).1 x) = ((P).operatorAt t (Conj.map (C*A)) (B*D)).1 x
    simp only [InterpolationPair.operatorAt,Conj.map_mul_eq]
    exact InterpolationSide.operatorAt_mul_apply _ _ _ _ _
  · intro x
    change ((P).operatorAt t (Conj.map A) B).2 (((P).operatorAt t (Conj.map C) D).2 x) = ((P).operatorAt t (Conj.map (C*A)) (B*D)).2 x
    simp only [InterpolationPair.operatorAt]
    exact InterpolationSide.operatorAt_mul_apply _ _ _ _ _

theorem normalizedFiberOperator_one (t : I) : normalizedFiberOperator DL DR len hproper hD 1 1 t=operatorId ((P).fieldPair.fiberPair t) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro x
    simp only [normalizedFiberOperator,InterpolationPair.operatorAt,Conj.map_one_eq,operatorId,id_apply]
    exact InterpolationSide.operatorAt_one_apply _ _ _
  · intro x
    simp only [normalizedFiberOperator,InterpolationPair.operatorAt,operatorId,id_apply]
    exact InterpolationSide.operatorAt_one_apply _ _ _

end Bost.Lafforgue.Dirac
