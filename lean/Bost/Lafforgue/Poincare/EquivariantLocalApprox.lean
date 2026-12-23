module

public import Bost.Lafforgue.Poincare.EquivariantLocalFrozen
public import Bost.Lafforgue.Poincare.EquivariantTransportApprox

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem JA_almost_equivariant_local {z₀ : ℝ × ℝ × ℝ≥0∞} (hz₀ : C.regionA z₀.1 z₀.2.1 z₀.2.2)
    (g : Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (a b : Fin N → ℂ × (V → Lam V)), (∀ i,C.IsTestF (a i).2 ∧ C.IsTestF (b i).2) ∧
      ∃ U ∈ 𝓝 z₀, ∃ W ∈ 𝓝 g, ∀ z ∈ U, ∀ g' ∈ W, ∀ (_ : Fact (1 ≤ z.2.2)), C.regionA z.1 z.2.1 z.2.2 →
        C.EquivariantApproxAt z.1 z.2.2 (C.EhatA z.1 z.2.1 z.2.2) (C.JAAmb z.2.1) g' ε a b := by
  obtain ⟨r⟩ := C.exists_localFrozenRank hz₀ g ε hε
  let T := r.T
  let α₀ := z₀.2.1
  refine ⟨T.N,fun i => thetaTest α₀ (T.a i),fun i => thetaTest (-α₀) (T.b i),
    fun i => ⟨C.thetaTest_isTest _ (T.ha i),C.thetaTest_isTest _ (T.hb i)⟩,r.U,r.hU,r.W,r.hW,?_⟩
  intro z hzU g' hg' inst hz'
  let t := z.1
  let α := z.2.1
  let p := z.2.2
  let s := t+α
  let F := T.F
  let G := T.G
  let F' := (C.frozenRankOp r.hR (α₀-α) F).op s p hz'.2.2
  let G' := (C.frozenRankDefect r.hR (α₀-α) F G).op s p hz'.2.2
  obtain ⟨hnO,hnJ,hL⟩ := r.bound z hzU g' hg' inst hz'
  have hFG := T.graph s p hz'.2.2
  have hG := (C.weightedResidual_graph hz'.2.2 α g').sub (C.frozenRank_graph r.hR (α₀-α) F G hz'.2.2 hFG)
  have hF' (y : ℂ × C.wLp s p) : C.hatEmbed s p (F' y) = C.finRankOp (fun i => thetaTest (α₀-α) (T.a i)) (fun i => thetaTest (-(α₀-α)) (T.b i)) (C.hatEmbed s p y) :=
    C.thetaMask_rank_embed r.hR (α₀-α) (s := s) (p := p) hz'.2.2 T.a T.b T.ha T.hb r.hRa r.hRb F (T.rank_embed s p hz'.2.2) y
  have h := C.JA_weightedApprox_transport (t := t) (α := α) (p := p) hz' g' (fun i => thetaTest (α₀-α) (T.a i)) (fun i => thetaTest (-(α₀-α)) (T.b i))
    (fun i => C.thetaTest_isTest _ (T.ha i)) F' (C.weightedResidualDefect hz'.2.2 α g'-G') hF' hG r.hη hL r.hε hnO hnJ
  simpa only [thetaTest_add,show α+(α₀-α)=α₀ by ring,show -α+ -(α₀-α) = -α₀ by ring] using h

end Chart

end Bost.Lafforgue
