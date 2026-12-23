module

public import Bost.Almost.DeRhamLeftGraphField
public import Bost.Almost.DeRhamLeftGraphUniform

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)


variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))

local notation "P" => fun z => ENNReal.ofReal (p z)
local notation "Q₀" => fun z => ENNReal.ofReal (q z)
local notation "σ" => leftJWeight t q hq1
local notation "hσ" => continuous_leftJWeight t q ht hq hq1
local notation "T" => fun z => C.thetaLeftContraction (q := Q₀ z) (hz z)


abbrev leftJRightWeight (z : Z) : ℝ × Ioi (0:ℝ) := (t z,⟨p z,zero_lt_one.trans (hp1 z)⟩)

local notation "ρ" => leftJRightWeight t p hp1
local notation "hσρ" => fun _ : Z => rfl

local instance leftField_expQ : ∀ z, Fact (1 ≤ ENNReal.ofReal ((σ z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hq1 z).le⟩

local instance leftField_expP : ∀ z, Fact (1 ≤ ENNReal.ofReal ((ρ z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hp1 z).le⟩

local instance leftField_holder : ∀ z, (ENNReal.ofReal ((ρ z).2.val)).HolderConjugate (ENNReal.ofReal ((σ z).2.val)) :=
  fun z => inferInstanceAs ((P z).HolderConjugate (Q₀ z))

local notation "F" => C.deRhamLeftField ρ σ hσ hσρ

abbrev deRhamLeftJFiber (z : Z) : (F).Fiber z →L[ℂ] (F).Fiber z := T z

include ht ha hp hq hp1 hq1 hz in
theorem deRhamLeftJFiber_core_approx (y : (F).Core) (z₀ : Z) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : (F).Core, ∀ᶠ z in 𝓝 z₀, ‖C.deRhamLeftJFiber t a p q ht hq hp1 hq1 hz z ((F).emb z y)-(F).emb z d‖ < ε :=
  C.thetaLeftContraction_core t a p q ht ha hp hq hp1 hq1 hz y z₀ ε hε

include ht ha hp hq hp1 hq1 hz in
theorem deRhamLeftJFiber_uniform : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖C.deRhamLeftJFiber t a p q ht hq hp1 hq1 hz z‖ ≤ M :=
  C.thetaLeftContraction_uniform t a p q ht ha hp hp1 hz

variable [T2Space Z]

include ht ha hp hq hp1 hq1 hz in
def deRhamLeftJSectionOp : (F).sections →L[ℂ] (F).sections := by
  let h := C.deRhamLeftJFiber_uniform t a p q ht ha hp hq hp1 hq1 hz
  exact (F).fieldOp (C.deRhamLeftJFiber t a p q ht hq hp1 hq1 hz) (Classical.choose h)
    (Classical.choose_spec h).1 (Classical.choose_spec h).2
    (C.deRhamLeftJFiber_core_approx t a p q ht ha hp hq hp1 hq1 hz)

include ht ha hp hq hp1 hq1 hz in
theorem deRhamLeftJSectionOp_eval (x : (F).sections) (z : Z) :
    (F).evalSec z (C.deRhamLeftJSectionOp t a p q ht ha hp hq hp1 hq1 hz x) =
      C.deRhamLeftJFiber t a p q ht hq hp1 hq1 hz z ((F).evalSec z x) := rfl


end Bost.Lafforgue.Chart
