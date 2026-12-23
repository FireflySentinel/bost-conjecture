module

public import Bost.Lafforgue.Poincare.Theta
public import Bost.Lafforgue.Poincare.EquivariantFarCore

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem far_field (K : Set (ℝ × ℝ≥0∞)) (hK : IsCompact K) (hKr : ∀ z ∈ K, C.region z.1 z.2)
    (ρ₀ ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℝ, ∀ u : V, ‖u‖ ≤ ρ₀ → ∀ z ∈ K, ∀ f : V → Lam V,
      MemLp (fun A => wt z.1 A • f A) z.2 C.vol → (∀ A, ‖A‖ ≤ N → f A = 0) →
      eLpNorm (fun A => wt z.1 A • (C.frmT (C.radialAt u (C.unfrm (C.Eraw f))) A -
          C.Iraw (C.Eraw f) A)) z.2 C.vol ≤
        ENNReal.ofReal ε * eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol :=
  C.far_field_core K hK hKr ρ₀ ε hε

end Chart

end Bost.Lafforgue
