module

public import Bost.Almost.DeRhamDifferentialParameter
public import Bost.Almost.DeRhamThetaStrong
public import Bost.Almost.DeRhamThetaGroupParameter
public import Bost.Almost.DeRhamCompactProduct
public import Bost.Almost.UnaugmentedCovariance
public import Bost.Almost.DeRhamContractionCompactUnit
public import Bost.Almost.DeRhamContractionCompactRemainder

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

theorem deRhamContractionGroup_parameterContinuous
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MulAction Q V] (C : Chart V Q)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (a : Z → ℝ) (ha : Continuous a)
    (t p q : ℝ) (hp : 1 < p) (hq : 1 < q) (n : ℕ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    [(ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q)]
    (hz : ∀ z, C.regionA t (a z) (ENNReal.ofReal p))
    (hA : ∀ z, ‖((a z/n:ℝ):ℂ) • C.rhoWedgeOp t (ENNReal.ofReal p)*
      C.KOp (s := t) ENNReal.ofReal_ne_top‖<1) :
    Continuous (fun z : Z × Q => C.deRhamContractionGroupFirst ENNReal.ofReal_ne_top (a z.1) n (hA z.1) z.2) ∧
    Continuous (fun z : Z × Q => C.deRhamContractionGroupSecond ENNReal.ofReal_ne_top (a z.1) n (hA z.1) (hz z.1) z.2) := by
  obtain ⟨hU₁,hI₁,hB₁⟩ := C.correction_family_continuous a ha t p n hA
  have hU : Continuous fun z => (C.deRhamCorrectionAmbient (t := t) ENNReal.ofReal_ne_top (a z) n (hA z)).val :=
    C.correction_family_at_one t p hU₁
  have hI : Continuous fun z => (C.deRhamCorrectionAmbient (t := t) ENNReal.ofReal_ne_top (a z) n (hA z))⁻¹.val :=
    C.correction_family_at_one t p hI₁
  have hB : Continuous fun z => C.deRhamCorrectedT (t := t) ENNReal.ofReal_ne_top (a z) n (hA z) :=
    C.correction_family_at_one t p hB₁
  have hPc := C.correctedProjection_parameter_continuous a ha t p q hp hq n hz hA hU hI
  have hP : Continuous fun z => C.deRhamCorrectedPForm (t := t) ENNReal.ofReal_ne_top (a z) n (hA z) (hz z) :=
    C.correction_family_at_one t p hPc
  let ρ : Z → ℝ × Ioi (0:ℝ) := fun _ => (t,⟨p,zero_lt_one.trans hp⟩)
  obtain ⟨M,hM,hJ₀⟩ := C.uniform_JAop_field_bound ρ a continuous_const ha hz
  have hJb (z : Z) : ‖C.deRhamThetaJForm (t := t) (p := ENNReal.ofReal p) (a z)‖≤M :=
    C.thetaRightJForm_norm_le (a z) M hM (hJ₀ z)
  have hJs (x : C.wLp t (ENNReal.ofReal p)) :
      Continuous fun z => C.deRhamThetaJForm (t := t) (p := ENNReal.ofReal p) (a z) x :=
    C.deRhamThetaJForm_strong_continuous a ha t p hp hz x
  have hJd (x : StrongDual ℂ (C.wLp t (ENNReal.ofReal p))) :
      Continuous fun z => compactDualMap (C.deRhamThetaJForm (t := t) (p := ENNReal.ofReal p) (a z)) x :=
    C.deRhamThetaJForm_dual_strong_continuous a ha t p q hp hq hz x
  have hE := (C.deRhamThetaJForm_defect_continuousOn (t := t) (p := ENNReal.ofReal p)
    (q := ENNReal.ofReal q)).comp_continuous
    ((ha.comp (continuous_fst (Y := Q))).prodMk continuous_snd) (fun z => hz z.1)
  exact contraction_parameter_continuous (W := Z × Q) Prod.fst continuous_fst
    (fun w => C.chartConjugation (s := t) (p := ENNReal.ofReal p) w.2)
    (fun z => (C.deRhamCorrectionAmbient (t := t) ENNReal.ofReal_ne_top (a z) n (hA z))⁻¹.val)
    (fun z => (C.deRhamCorrectionAmbient (t := t) ENNReal.ofReal_ne_top (a z) n (hA z)).val)
    (fun z => C.deRhamThetaJForm (t := t) (p := ENNReal.ofReal p) (a z))
    (fun z => C.deRhamCorrectedT (t := t) ENNReal.ofReal_ne_top (a z) n (hA z))
    (fun z => C.deRhamCorrectedPForm (t := t) ENNReal.ofReal_ne_top (a z) n (hA z) (hz z))
    hI hU hB hP hI₁ hU₁ hB₁ hPc hE M hJb hJs hJd
    (C.contraction_family_compact_inverse a t p hp n hA)
    (C.contraction_family_compact_unit a t p hp n hA)
    (C.contraction_family_compact_remainder a t p hp n hA)
    (fun z => C.deRhamCorrectedJForm (t := t) ENNReal.ofReal_ne_top (a z) n (hA z))
    (fun z x => C.contraction_family_JForm_apply a t p n hA z x)

end Bost.Lafforgue.Chart
