module

public import Bost.Lafforgue.Poincare.EquivariantFrozenApprox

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

structure CompatibleGraphRank where
  N : ℕ
  a : Fin N → ℂ × (V → Lam V)
  b : Fin N → ℂ × (V → Lam V)
  ha : ∀ i,C.IsTestF (a i).2
  hb : ∀ i,C.IsTestF (b i).2
  F : C.CompatibleOperator
  G : C.CompatibleOperator
  rank_embed : ∀ s p [Fact (1 ≤ p)] (hz : C.region s p) (x : ℂ × C.wLp s p),
    C.hatEmbed s p (F.op s p hz x) = C.finRankOp a b (C.hatEmbed s p x)
  graph : ∀ s p [Fact (1 ≤ p)] (hz : C.region s p), AnticommutatorOn (C.Ehat s p) (F.op s p hz) (G.op s p hz)

theorem compatibleGraphRank_approx {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (S B : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p))
    (hS : AnticommutatorOn (C.Ehat s p) S B) (hSc : IsCompactOperator S) (hBc : IsCompactOperator B)
    (ε : ℝ) (hε : 0 < ε) : ∃ T : C.CompatibleGraphRank, ‖S-T.F.op s p hz‖ ≤ ε ∧ ‖B-T.G.op s p hz‖ ≤ ε := by
  obtain ⟨R,φ,A',B',r,N,a,b,ha,hb,hR,hSn,hBn⟩ := C.compatibleReg_approx hz S B hS hSc hBc ε hε
  let P := C.compatibleRegP r
  let D := C.compatibleRegL r
  let E := C.compatibleRegR r
  let T := C.compatibleRank a b ha hb
  let F := P.comp (T.comp P)
  let G := (D.comp (T.comp P)).add (P.comp (T.comp E))
  let a' := fun i => C.smoothRankOutput R φ (a i)
  let b' := fun i => C.smoothRankInput R φ (b i)
  have ha' (i : Fin N) : C.IsTestF (a' i).2 := C.smoothRankOutput_test hR φ (a i) (ha i)
  have hb' (i : Fin N) : C.IsTestF (b' i).2 := C.smoothRankInput_test hR φ (b i) (hb i)
  let U : C.CompatibleGraphRank := ⟨N,a',b',ha',hb',F,G,fun s p _ hz x => C.compatibleReg_rank_embed hR r a b ha hb hz x,
    fun s p _ hz => regularized_rank_graph (r s p hz).hatP (r s p hz).L (r s p hz).rightD (T.op s p hz)
      (r s p hz).graph_L (r s p hz).graph_R⟩
  exact ⟨U,hSn,hBn⟩

end Chart

end Bost.Lafforgue
