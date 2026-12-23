module

public import Bost.Almost.NormalizedPairOperators

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped unitInterval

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
local notation "A" => InterpolationPair.covariance P
local notation "op" => normalizedFiberOperator DL DR len hproper hD

variable (C D : E →L[ℂ] E)

theorem normalizedFiberOperator_sub (S T : E →L[ℂ] E) (t : I) : op C D t-op S T t=op (C-S) (D-T) t := by
  change (P).pairOperatorAt t ((Conj.map C : Conj E →L[ℂ] Conj E),D)-(P).pairOperatorAt t ((Conj.map S : Conj E →L[ℂ] Conj E),T)=(P).pairOperatorAt t ((Conj.map (C-S) : Conj E →L[ℂ] Conj E),D-T)
  rw [← map_sub,Conj.map_sub_eq]
  rfl

theorem normalizedFiberOperator_neg (t : I) : -op C D t=op (-C) (-D) t := by
  change -(P).pairOperatorAt t ((Conj.map C : Conj E →L[ℂ] Conj E),D)=(P).pairOperatorAt t ((Conj.map (-C) : Conj E →L[ℂ] Conj E),-D)
  rw [← map_neg,Conj.map_neg_eq]
  rfl

theorem normalizedFiberOperator_translate (t : I) (g : G) :
    ((A).fiberGroup (P).fieldPair t).translate g (op C D t) =
      op (DL.interpolatedOp t g*C*DL.interpolatedOp t g⁻¹) (DR.interpolatedOp t g*D*DR.interpolatedOp t g⁻¹) t := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro x
    let L := (DL.toInterpolationSide len hproper).conjugate
    let E₀ := L.iso t
    change E₀ ((Conj.map (DL.interpolatedOp t g) : Conj E →L[ℂ] Conj E) (E₀.symm (E₀ ((Conj.map C : Conj E →L[ℂ] Conj E) (E₀.symm (E₀ ((Conj.map (DL.interpolatedOp t g⁻¹) : Conj E →L[ℂ] Conj E) (E₀.symm x)))))))) = _
    rw [E₀.symm_apply_apply,E₀.symm_apply_apply]
    rfl
  · intro x
    let R := DR.toInterpolationSide len hproper
    let E₀ := R.iso t
    change E₀ (DR.interpolatedOp t g (E₀.symm (E₀ (D (E₀.symm (E₀ (DR.interpolatedOp t g⁻¹ (E₀.symm x)))))))) = _
    rw [E₀.symm_apply_apply,E₀.symm_apply_apply]
    rfl

theorem normalizedFiberOperator_compact (t : I) (hCom : Commute PL PR)
    (hC : IsCompactOperator C) (hD' : IsCompactOperator D) (hCD : star C*(Q t)=(Q t)*D) :
    op C D t ∈ ((P).fieldPair.fiberPair t).compactOperators := by
  have hp := hilbertPairWeight_nonneg PL PR DL.graphWeight_nonneg DR.graphWeight_nonneg hCom t
  have hI := hilbertPairWeight_injective PL PR DL.graphWeight_nonneg DR.graphWeight_nonneg DL.graphWeight_injective DR.graphWeight_injective t
  have hK := weightedHilbertOperator_compact (Q t) (hilbertPairWeight_norm PL PR t) hp hI C D hC hD' hCD
  change (P).pairOperatorAt t ((Conj.map C : Conj E →L[ℂ] Conj E),D) ∈ ((P).fieldPair.fiberPair t).compactOperators
  exact (P).pairOperatorAt_compact t _ hK

end Bost.Lafforgue.Dirac
