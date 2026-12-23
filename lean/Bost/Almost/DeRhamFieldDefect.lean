module

public import Bost.Almost.DeRhamFieldOperatorAlgebra
public import Bost.Almost.FieldCompactGlue

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue.FieldPair

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {P : FieldPair Z} {G : Type} [Group G] [TopologicalSpace G] {len : ContinuousLength G}
    (A : P.ActionData len) (T : P.OperatorFamily)

abbrev OperatorFamily.sectionDefect (g : G) : P.toBanachPair.Operator :=
  (A.sectionGroup P).translate g T.sectionOp-T.sectionOp

abbrev OperatorFamily.fiberDefect (z : Z) (g : G) : (P.fiberPair z).Operator :=
  (A.fiberGroup P z).translate g (T.fiber z)-T.fiber z

theorem OperatorFamily.defect_evaluates (g : G) :
    P.Evaluates (T.sectionDefect A g) (fun z => T.fiberDefect A z g) :=
  (T.evaluates.translate A g).sub T.evaluates

theorem OperatorFamily.defect_compact (g : G)
    (h : ∀ z ε, 0 < ε → ∃ (U : Set Z), IsOpen U ∧ z ∈ U ∧
      ∃ (n : ℕ) (x : Fin n → P.R.Core) (y : Fin n → P.L.Core),
      ∀ w ∈ U, ‖T.fiberDefect A w g-∑ i, (P.fiberPair w).rankOne (P.R.emb w (x i)) (P.L.emb w (y i))‖ ≤ ε) :
    T.sectionDefect A g ∈ P.toBanachPair.compactOperators :=
  P.evaluates_compact_of_local_coreApprox _ _ (T.defect_evaluates A g) h

theorem OperatorFamily.defect_continuousAt (g : G)
    (h : ∀ z ε, 0 < ε → ∃ (U : Set Z), IsOpen U ∧ z ∈ U ∧ ∃ W ∈ 𝓝 g,
      ∃ (n : ℕ) (x : Fin n → P.R.Core) (y : Fin n → P.L.Core),
      ∀ w ∈ U, ∀ k ∈ W, ‖T.fiberDefect A w k-∑ i, (P.fiberPair w).rankOne (P.R.emb w (x i)) (P.L.emb w (y i))‖ ≤ ε) :
    ContinuousAt (fun k => T.sectionDefect A k) g := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε/3
  have hδ : 0 < δ := div_pos hε (by norm_num)
  choose U hU hUz W hW n x y happrox using fun z => h z δ hδ
  have hcover : (univ : Set Z) ⊆ ⋃ z,U z := fun z _ => mem_iUnion.mpr ⟨z,hUz z⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hmem : (⋂ z : I, W z.val) ∈ 𝓝 g := Filter.iInter_mem.mpr fun z => hW z.val
  filter_upwards [hmem] with k hk
  rw [dist_eq_norm]
  refine (((T.defect_evaluates A k).sub (T.defect_evaluates A g)).norm_le (by positivity : 0 ≤ 2*δ) fun w => ?_).trans_lt ?_
  · obtain ⟨z,hz,hw⟩ := mem_iUnion₂.mp (hI (mem_univ w))
    have hk' := (mem_iInter.mp hk) (⟨z,hz⟩ : I)
    have hkg := happrox z w hw k hk'
    have hgg := happrox z w hw g (mem_of_mem_nhds (hW z))
    exact (norm_sub_le_norm_sub_add_norm_sub (T.fiberDefect A w k) (∑ i, (P.fiberPair w).rankOne (P.R.emb w (x z i)) (P.L.emb w (y z i))) (T.fiberDefect A w g)).trans
      (by rw [norm_sub_rev _ (T.fiberDefect A w g)]; linarith)
  · dsimp only [δ]
    linarith

section Algebra

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]
    {β : IsometricAction ℂ G B} {E : BanachPair ℂ B}
    (W : WeightedPairedCovariance (IsometricAction.trivial : IsometricAction ℂ G ℂ) β len E)

structure ContinuousCompactDefect (T : E.Operator) : Prop where
  module : E.IsModuleOperator T
  compact (g : G) : W.group.translate g T-T ∈ E.compactOperators
  continuous : Continuous fun g => W.group.translate g T-T

theorem ContinuousCompactDefect.add {T U : E.Operator}
    (hT : ContinuousCompactDefect W T) (hU : ContinuousCompactDefect W U) :
    ContinuousCompactDefect W (T+U) := by
  have h (g : G) : W.group.translate g (T+U)-(T+U) =
    (W.group.translate g T-T)+(W.group.translate g U-U) := by
    rw [map_add]
    abel
  exact ⟨isModuleOperator_add hT.module hU.module,
    fun g => (h g).symm ▸ E.compactOperators.add_mem (hT.compact g) (hU.compact g),
    (hT.continuous.add hU.continuous).congr fun g => (h g).symm⟩

theorem ContinuousCompactDefect.comp [IsTopologicalGroup G] {T U : E.Operator}
    (hT : ContinuousCompactDefect W T) (hU : ContinuousCompactDefect W U) :
    ContinuousCompactDefect W (composeOperator T U) := by
  have h (g : G) : W.group.translate g (composeOperator T U)-composeOperator T U =
      composeOperator (W.group.translate g T) (W.group.translate g U-U)+
        composeOperator (W.group.translate g T-T) U := by
    rw [W.translate_compose,compose_sub_left,compose_sub_right]
    abel
  refine ⟨compose_isModuleOperator hT.module hU.module,fun g => ?_,?_⟩
  · rw [h]
    exact E.compactOperators.add_mem (translate_compose_mem W hT.module (hU.compact g) g)
      (compose_compact_right hU.module (hT.compact g))
  · have h₁ := continuous_translate_compose W hT.module hU.continuous hU.compact
    have h₂ := continuous_compose hT.continuous (continuous_const (y := U))
    exact (h₁.add h₂).congr fun g => (h g).symm

end Algebra

end Bost.Lafforgue.FieldPair
