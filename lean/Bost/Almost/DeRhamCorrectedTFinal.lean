module
public import Bost.Almost.DeRhamCorrectedTCompact
@[expose] public section
noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal
namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "Y" => C.wLp s p
local notation "φ" => C.chartConjugation (s := s) (p := p)

theorem correctedT_remainder_compact (hp₁ : 1 < p) (hp : p ≠ ∞) (a : ℝ) (n : ℕ)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp s p*C.KOp (s := s) hp‖ < 1) (g : Q) :
    IsCompactOperator (↑(φ g (differentialRemainder
      (fun _ => (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp (a/n) hA).val)
      (C.correctionStepAmbientB (t := s) (p := p) hp a n) n)-
      differentialRemainder (fun _ => (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp (a/n) hA).val)
      (C.correctionStepAmbientB (t := s) (p := p) hp a n) n) : Y → Y) :=
  compact_difference_remainder (φ g).toRingHom
    (fun _ => (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp (a/n) hA).val)
    (C.correctionStepAmbientB (t := s) (p := p) hp a n)
    (fun _ => C.correctionStep_groupCompact (s := s) (p := p) hp₁ hp g (a/n) hA)
    (C.correctionStepAmbientB_groupCompact (s := s) (p := p) hp₁ hp a n g) n

theorem correctedT_groupCompact (hp₁ : 1 < p) (hp : p ≠ ∞) (a : ℝ) (n : ℕ)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp s p*C.KOp (s := s) hp‖ < 1) (g : Q) :
    IsCompactOperator (↑(φ g (C.deRhamCorrectedT (t := s) hp a n hA)-C.deRhamCorrectedT (t := s) hp a n hA) : Y → Y) :=
  compact_difference_conj_mul (φ g) (C.deRhamCorrectionAmbient (t := s) (p := p) hp a n hA)⁻¹.val
    (differentialRemainder (fun _ => (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp (a/n) hA).val)
      (C.correctionStepAmbientB (t := s) (p := p) hp a n) n)
    (C.deRhamCorrectionAmbient_inv_groupCompact (s := s) (p := p) hp₁ hp g a n hA)
    (C.correctedT_remainder_compact hp₁ hp a n hA g)

end Bost.Lafforgue.Chart
