module
public import Bost.Almost.DeRhamAmbientField
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {Z : Type*} [TopologicalSpace Z] (t p q : Z → ℝ) (ht : Continuous t) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]

local notation "P" => fun z => ENNReal.ofReal (p z)
local notation "Q₀" => fun z => ENNReal.ofReal (q z)
local notation "ρ" => leftJRightWeight t p hp1
local notation "hρ" => ht.prodMk (hp.subtype_mk (fun z => zero_lt_one.trans (hp1 z)))
local notation "σ" => leftJWeight t q hq1
local notation "hσ" => continuous_leftJWeight t q ht hq hq1

def deRhamAmbientFieldPair : FieldPair Z where
  L := C.deRhamAmbientField σ hσ
  R := C.deRhamAmbientField ρ hρ
  pair z := C.formBilinear (s := t z) (p := P z) (q := Q₀ z)
  pair_le z x y := ((C.formBilinear (s := t z) (p := P z) (q := Q₀ z)).le_opNorm₂ x y).trans
    (by have h := C.formBilinear_norm (s := t z) (p := P z) (q := Q₀ z); gcongr; exact h)
  corePair := C.testFormPairing
  pair_emb z y x := (C.testFormPairing_independent (s := t z) (p := P z) (q := Q₀ z) y x).trans
    (C.testFormPairing_apply y x).symm

end Bost.Lafforgue.Chart
