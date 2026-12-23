module

public import Bost.Almost.DeRhamZeroCycle
public import Bost.Almost.DeRhamZeroGrade
public import Bost.Almost.DeRhamCorrectedContraction
public import Bost.Almost.DeRhamFieldCorrected
public import Bost.Almost.DeRhamGraphRegularization
public import Bost.Almost.GraphLengthChange
public import Bost.Almost.UnaugmentedUnit

@[expose] public noncomputable section

open ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped ENNReal

namespace Bost.Lafforgue

namespace Chart

set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped unitInterval

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MulAction Q V] (C : Chart V Q)
    (t a p q : I → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))

local notation "P" z => ENNReal.ofReal (p z)
local notation "Q₀" z => ENNReal.ofReal (q z)
local notation "ρ" => leftJRightWeight t p hp1
local notation "hρ" => ht.prodMk (hp.subtype_mk (fun z => zero_lt_one.trans (hp1 z)))
local notation "σw" => leftJWeight t q hq1
local notation "hσw" => continuous_leftJWeight t q ht hq hq1

local instance zeroJ_expP : ∀ z, Fact (1 ≤ ENNReal.ofReal ((ρ z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hp1 z).le⟩

local instance zeroJ_expQ : ∀ z, Fact (1 ≤ ENNReal.ofReal ((σw z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hq1 z).le⟩

local instance zeroJ_expHolder : ∀ z, (ENNReal.ofReal ((ρ z).2.val)).HolderConjugate (ENNReal.ofReal ((σw z).2.val)) :=
  fun z => inferInstanceAs ((P z).HolderConjugate (Q₀ z))

local notation "F" => C.deRhamChainField t p q ht hp hq hp1 hq1
local notation "Γ" => C.deRhamGammaFiberFamily t p q ht hp hq hp1 hq1
local notation "τ" => C.deRhamFieldFredholm t a p q ht ha hp hq hp1 hq1 hz
local notation "D" => C.deRhamFieldCorrectedDifferential t a p q ht ha hp hq hp1 hq1
local notation "J" => C.deRhamFieldCorrectedContraction t a p q ht ha hp hq hp1 hq1 hz

omit [IsTopologicalGroup Q] in
theorem deRhamFieldContraction_zero_right (z : I) (ha₀ : a z=0) (hz₀ : C.regionA (t z) 0 (P z))
    (y : C.Edom (t z) (P z)) :
    ((J).fiber z).2 y = C.deRhamRightContraction (C.region_of_regionA_zero hz₀) y := by
  have h₀ (b : ℝ) (hb : b=0)
      (hG' : ‖((b/(C.deRhamCorrectionCount t a p q ht ha hp hq hp1 hq1:ℝ):ℝ):ℂ) •
          C.rhoWedgeGraph (t := t z) (p := P z) *
        C.localKGraph (s := t z) ENNReal.ofReal_ne_top‖ < 1) (hb' : C.regionA (t z) b (P z)) :
      C.deRhamCorrectedJ ENNReal.ofReal_ne_top b
        (C.deRhamCorrectionCount t a p q ht ha hp hq hp1 hq1) hG' hb' =
          C.deRhamRightContraction (C.region_of_regionA_zero hz₀) := by
    subst b
    exact C.deRhamCorrectedJ_zero ENNReal.ofReal_ne_top _ hG' hb'
  exact DFunLike.congr_fun ((C.deRhamFieldCorrectedContraction_right
    t a p q ht ha hp hq hp1 hq1 hz z).trans
      (h₀ (a z) ha₀ (C.deRhamFieldGraphBound t a p q ht ha hp hq hp1 hq1 z) (hz z))) y

end Chart

end Bost.Lafforgue
