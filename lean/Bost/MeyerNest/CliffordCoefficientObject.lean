module

public import Bost.Almost.Clifford
public import Bost.Almost.InducedDiagonalNull
public import Bost.MeyerNest.DoubledSymmetricGroup

@[expose] public noncomputable section

open scoped ZeroAtInfty

namespace Bost.Lafforgue.Chart

open Analytic Dirac KK

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q)

def cliffordKKObject : Obj.{0} ℂ Q := by
  let : SecondCountableTopology (CliffordFibre V) :=
    (Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding (Subtype.val : CliffordFibre V → (Lam V →L[ℂ] Lam V))).secondCountableTopology
  exact actionObject C.cliffordAction

end Bost.Lafforgue.Chart

namespace Bost.Lafforgue.SymGroup

open KK

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : SymGroup ι)
  {G : Type} [Group G] [TopologicalSpace G] (q : G →* S.G) (hq : Continuous q)

abbrev doubledCliffordObject : Obj.{0} ℂ G :=
  letI : LocallyCompactSpace (Matrix (ι × Fin 2) (ι × Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (ι × Fin 2 → ι × Fin 2 → ℝ))
  letI : LocallyCompactSpace S.doubled.G := S.doubled.isClosed_G.locallyCompactSpace
  S.doubled.chart.cliffordKKObject.pullback (S.doubledDiagonal.comp q) (S.continuous_doubledDiagonal.comp hq)

end Bost.Lafforgue.SymGroup
