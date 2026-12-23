module

public import Bost.Almost.DeRhamZeroRightD
public import Bost.Almost.DeRhamZeroRightJ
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

theorem normalizedFamily_right_apply {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {P : FieldPair Z}
    (A B : P.OperatorFamily) (z : Z) (x : P.R.Fiber z) :
    ((A.add (B.comp (A.comp B))).fiber z).2 x =
      (A.fiber z).2 x + (B.fiber z).2 ((A.fiber z).2 ((B.fiber z).2 x)) := rfl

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

local instance zero_expP : ∀ z, Fact (1 ≤ ENNReal.ofReal ((ρ z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hp1 z).le⟩

local instance zero_expQ : ∀ z, Fact (1 ≤ ENNReal.ofReal ((σw z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hq1 z).le⟩

local instance zero_expHolder : ∀ z, (ENNReal.ofReal ((ρ z).2.val)).HolderConjugate (ENNReal.ofReal ((σw z).2.val)) :=
  fun z => inferInstanceAs ((P z).HolderConjugate (Q₀ z))

local notation "F" => C.deRhamChainField t p q ht hp hq hp1 hq1
local notation "Γ" => C.deRhamGammaFiberFamily t p q ht hp hq hp1 hq1
local notation "τ" => C.deRhamFieldFredholm t a p q ht ha hp hq hp1 hq1 hz
local notation "D" => C.deRhamFieldCorrectedDifferential t a p q ht ha hp hq hp1 hq1
local notation "J" => C.deRhamFieldCorrectedContraction t a p q ht ha hp hq hp1 hq1 hz

omit [IsTopologicalGroup Q] in
theorem deRhamFieldFredholm_zero_right (z : I) (ha₀ : a z=0) (hz₀ : C.regionA (t z) 0 (P z))
    (x : C.Edom (t z) (P z)) :
    ((τ).fiber z).2 x =
      C.deRhamRightGraphDifferential (s := t z) (p := P z) x +
        C.deRhamRightContraction (C.region_of_regionA_zero hz₀)
          (C.deRhamRightGraphDifferential (s := t z) (p := P z)
            (C.deRhamRightContraction (C.region_of_regionA_zero hz₀) x)) := by
  have hD := C.deRhamFieldDifferential_zero_right t a p q ht ha hp hq hp1 hq1 z ha₀ hz₀
  have hJ := C.deRhamFieldContraction_zero_right t a p q ht ha hp hq hp1 hq1 hz z ha₀ hz₀
  refine (normalizedFamily_right_apply (D) (J) z x).trans ?_
  exact congrArg₂ (·+·) (hD x) ((hJ _).trans (congrArg _ ((hD _).trans (congrArg _ (hJ x)))))

end Chart

end Bost.Lafforgue
