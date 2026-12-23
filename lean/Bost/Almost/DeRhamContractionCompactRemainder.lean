module

public import Bost.Almost.DeRhamContractionFamily

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MulAction Q V] (C : Chart V Q)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (a : Z → ℝ) (ha : Continuous a)
    (t p q : ℝ) (hp : 1 < p) (hq : 1 < q) (n : ℕ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    [(ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q)]
    (hz : ∀ z, C.regionA t (a z) (ENNReal.ofReal p))
    (hA : ∀ z, ‖((a z/n:ℝ):ℂ) • C.rhoWedgeOp t (ENNReal.ofReal p)*
      C.KOp (s := t) ENNReal.ofReal_ne_top‖<1)

local notation "P" => ENNReal.ofReal p
local notation "R" => ENNReal.ofReal q
local notation "X" => C.wLp t P
local notation "φ" => C.chartConjugation (s := t) (p := P)
local notation "U" z => C.deRhamCorrectionAmbient (t := t) ENNReal.ofReal_ne_top (a z) n (hA z)
local notation "J" z => C.deRhamThetaJForm (t := t) (p := P) (a z)
local notation "j" z => C.deRhamCorrectedJForm (t := t) ENNReal.ofReal_ne_top (a z) n (hA z)
local notation "B" z => C.deRhamCorrectedT (t := t) ENNReal.ofReal_ne_top (a z) n (hA z)
local notation "Pc" z => C.deRhamCorrectedPForm (t := t) ENNReal.ofReal_ne_top (a z) n (hA z) (hz z)
local notation "b" => C.formBilinear (s := t) (p := P) (q := R)

omit [IsTopologicalGroup Q] [TopologicalSpace Z] [CompactSpace Z] in
include hp in
theorem contraction_family_compact_remainder (w : Z × Q) :
    IsCompactOperator (φ w.2 (B w.1)-B w.1 : X →L[ℂ] X) :=
  C.correctedT_groupCompact (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top (a w.1) n (hA w.1) w.2

omit [IsTopologicalGroup Q] [TopologicalSpace Z] [CompactSpace Z] in
theorem contraction_family_JForm_apply (z : Z) (x : X) :
    C.deRhamCorrectedJForm (t := t) ENNReal.ofReal_ne_top (a z) n (hA z) x =
      (C.deRhamCorrectionAmbient (t := t) ENNReal.ofReal_ne_top (a z) n (hA z))⁻¹.val
        (C.deRhamThetaJForm (t := t) (p := P) (a z)
          ((C.deRhamCorrectionAmbient (t := t) ENNReal.ofReal_ne_top (a z) n (hA z)).val x)) := by
  unfold deRhamCorrectedJForm
  rw [mul_apply_eq_comp,mul_apply_eq_comp]

end Chart
end Bost.Lafforgue
