module

public import Bost.Lafforgue.Poincare.EquivariantHatWeightCompact

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

theorem compact_conjugate_difference {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A J M Mi : E →L[ℂ] E) (hi : ∀ x, Mi (M x) = x)
    (hR : IsCompactOperator (A-J)) (hB : IsCompactOperator (J.comp M-M.comp J)) :
    IsCompactOperator (Mi.comp (A.comp M)-J) := by
  have he : Mi.comp (A.comp M)-J = Mi.comp ((A-J).comp M)+Mi.comp (J.comp M-M.comp J) := by
    ext x
    simp only [add_apply,sub_apply,ContinuousLinearMap.comp_apply,map_sub,hi]
    abel
  rw [he]
  exact ((hR.comp_clm M).clm_comp Mi).add (hB.clm_comp Mi)

theorem compact_conjugate_defect {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A J M Mi B Bi : E →L[ℂ] E)
    (hR : IsCompactOperator (A-J)) (hBi : IsCompactOperator (Bi.comp J)) (hB : IsCompactOperator (J.comp B)) :
    IsCompactOperator (Bi.comp (A.comp M)-Mi.comp (A.comp B)) := by
  have hl : Bi.comp A = Bi.comp (A-J)+Bi.comp J := by
    ext x
    simp only [add_apply,sub_apply,ContinuousLinearMap.comp_apply,map_sub,sub_add_cancel]
  have hr : A.comp B = (A-J).comp B+J.comp B := by
    ext x
    simp only [add_apply,sub_apply,ContinuousLinearMap.comp_apply,sub_add_cancel]
  have h1 : IsCompactOperator (Bi.comp A) := hl ▸ (hR.clm_comp Bi).add hBi
  have h2 : IsCompactOperator (A.comp B) := hr ▸ (hR.comp_clm B).add hB
  exact (h1.comp_clm M).sub (h2.clm_comp Mi)

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def hatConjugateJ {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (C.hatActOp s p hz.2.2.1.le g).comp ((C.Jop s p).comp (C.hatActOp s p hz.2.2.1.le g⁻¹))

theorem hatConjugateJ_graph {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q) :
    AnticommutatorOn (C.Ehat s p) (C.hatConjugateJ hz g) (ContinuousLinearMap.id ℂ _) :=
  AnticommutatorOn.conj_chain (C.hatActOp_inv hz.2.2.1.le g) (C.hatActOp_mem_Ehat hz g⁻¹)
    (C.hatActOp_mem_Ehat hz g) (C.Jop_mem_Ehat hz)

noncomputable def weightedResidualOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (C.hatWeightOp (-α) g).comp ((C.hatConjugateJ hz g).comp (C.hatWeightOp α g)) - C.Jop s p

noncomputable def weightedResidualDefect {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (C.hatWeightDefect hz (-α) g).comp ((C.hatConjugateJ hz g).comp (C.hatWeightOp α g)) -
    (C.hatWeightOp (-α) g).comp ((C.hatConjugateJ hz g).comp (C.hatWeightDefect hz α g))

theorem weightedResidual_graph {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    AnticommutatorOn (C.Ehat s p) (C.weightedResidualOp hz α g) (C.weightedResidualDefect hz α g) :=
  AnticommutatorOn.conj_difference (C.hatWeightOp_inv α g) (C.hatWeight_graph hz α g) (C.hatWeight_graph hz (-α) g)
    (C.hatConjugateJ_graph hz g) (C.Jop_mem_Ehat hz)

theorem weightedResidual_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    IsCompactOperator (C.weightedResidualOp hz α g) :=
  compact_conjugate_difference (C.hatConjugateJ hz g) (C.Jop s p) (C.hatWeightOp α g) (C.hatWeightOp (-α) g)
    (C.hatWeightOp_inv α g) (C.hatResidualOp_compact hz g) (C.hatWeightJComm_compact hz α g)

theorem weightedResidualDefect_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    IsCompactOperator (C.weightedResidualDefect hz α g) :=
  compact_conjugate_defect (C.hatConjugateJ hz g) (C.Jop s p) (C.hatWeightOp α g) (C.hatWeightOp (-α) g)
    (C.hatWeightDefect hz α g) (C.hatWeightDefect hz (-α) g) (C.hatResidualOp_compact hz g)
    (C.hatWeightDefect_Jop_compact_left hz (-α) g) (C.hatWeightDefect_Jop_compact_right hz α g)

end Chart

end Bost.Lafforgue
