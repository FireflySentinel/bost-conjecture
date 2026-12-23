module

public import Bost.Almost.FieldCycle

@[expose] public noncomputable section

open Set Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue.FieldPair

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {P : FieldPair Z} (hL : ∀ z, DenseRange (P.L.emb z)) (hR : ∀ z, DenseRange (P.R.emb z))

namespace Evaluates

section Norm

variable {S : P.toBanachPair.Operator} {s : ∀ z, (P.fiberPair z).Operator} (hs : P.Evaluates S s)

include hL hR hs in
theorem fiber_norm_le (z : Z) : ‖s z‖≤2*‖S‖ := by
  apply max_le
  · apply opNorm_le_bound _ (by positivity)
    intro x
    obtain ⟨y,hy,hyn⟩ := P.L.fieldEval_preimage_bound hL z x
    rw [show (s z).1 x=P.L.evalSec z (S.1 y) from
      (congrArg (s z).1 hy.symm).trans (hs.left y z).symm]
    calc
      _ ≤ ‖S.1 y‖ := P.L.norm_apply_le (S.1 y).val z
      _ ≤ ‖S.1‖*‖y‖ := S.1.le_opNorm y
      _ ≤ ‖S‖*(2*‖x‖) := mul_le_mul (norm_fst_le S) hyn (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  · apply opNorm_le_bound _ (by positivity)
    intro x
    obtain ⟨y,hy,hyn⟩ := P.R.fieldEval_preimage_bound hR z x
    rw [show (s z).2 x=P.R.evalSec z (S.2 y) from
      (congrArg (s z).2 hy.symm).trans (hs.right y z).symm]
    calc
      _ ≤ ‖S.2 y‖ := P.R.norm_apply_le (S.2 y).val z
      _ ≤ ‖S.2‖*‖y‖ := S.2.le_opNorm y
      _ ≤ ‖S‖*(2*‖x‖) := mul_le_mul (norm_snd_le S) hyn (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring

omit [T2Space Z] in
private theorem eval_smul {T : P.toBanachPair.Operator} {u : ∀ z, (P.fiberPair z).Operator}
    (h : P.Evaluates T u) (c : ℂ) : P.Evaluates (c • T) (fun z => c • u z) :=
  ⟨fun x z => (map_smul (P.L.evalSec z) c (T.1 x)).trans (congrArg (c • ·) (h.left x z)),
    fun x z => (map_smul (P.R.evalSec z) c (T.2 x)).trans (congrArg (c • ·) (h.right x z))⟩

include hL hR hs in
theorem fiber_compact (hS : S ∈ P.toBanachPair.compactOperators) (z : Z) :
    s z ∈ (P.fiberPair z).compactOperators := by
  let E := P.toBanachPair
  let B := P.fiberPair z
  let R := Set.range fun k : E.Right × E.Left => E.rankOne k.1 k.2
  have hSpan {T : E.Operator} (hT : T ∈ Submodule.span ℂ R) :
      ∃ u : ∀ z, (P.fiberPair z).Operator, P.Evaluates T u ∧ u z ∈ B.compactOperators := by
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨⟨x,y⟩,rfl⟩ := hT
      exact ⟨_,Evaluates.rankOne x y,B.rankOne_mem_compact _ _⟩
    | zero => exact ⟨fun _ => 0,⟨fun _ _ => map_zero _,fun _ _ => map_zero _⟩,B.compactOperators.zero_mem⟩
    | add T U _ _ hT hU =>
      obtain ⟨v,hTv,hvc⟩ := hT
      obtain ⟨w,hUw,hwc⟩ := hU
      exact ⟨_,hTv.add hUw,B.compactOperators.add_mem hvc hwc⟩
    | smul c T _ ih =>
      obtain ⟨v,hTv,hvc⟩ := ih
      exact ⟨_,eval_smul hTv c,B.compactOperators.smul_mem c hvc⟩
  have hc : s z ∈ closure (B.compactOperators : Set B.Operator) := by
    apply Metric.mem_closure_iff.mpr
    have hSc : S ∈ closure (Submodule.span ℂ R : Set E.Operator) := hS
    have hn := Metric.mem_closure_iff.mp hSc
    intro ε hε
    obtain ⟨T,hT,hST⟩ := hn (ε/2) (half_pos hε)
    obtain ⟨u,hu,huc⟩ := hSpan hT
    refine ⟨u z,huc,?_⟩
    rw [dist_eq_norm] at hST ⊢
    exact ((hs.sub hu).fiber_norm_le hL hR z).trans_lt (by linarith)
  change s z ∈ (B.compactOperators : Set B.Operator)
  rw [← B.isClosed_compactOperators.closure_eq]
  exact hc

end Norm

variable {W : Type*} [TopologicalSpace W] {S : W → P.toBanachPair.Operator}
    {s : W → ∀ z, (P.fiberPair z).Operator}

include hL hR in
theorem continuous_fiber (hs : ∀ w, P.Evaluates (S w) (s w)) (hS : Continuous S) (z : Z) :
    Continuous fun w => s w z := by
  apply continuous_iff_continuousAt.mpr
  intro w
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := Metric.tendsto_nhds.mp (hS.tendsto w) (ε/2) (half_pos hε)
  filter_upwards [h] with v hv
  rw [dist_eq_norm] at hv ⊢
  exact (((hs v).sub (hs w)).fiber_norm_le hL hR z).trans_lt (by linarith)

end Evaluates
end Bost.Lafforgue.FieldPair
