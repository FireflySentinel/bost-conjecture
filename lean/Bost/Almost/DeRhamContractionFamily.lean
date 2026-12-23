module

public import Bost.Almost.DeRhamDifferentialParameter
public import Bost.Almost.DeRhamThetaStrong
public import Bost.Almost.DeRhamThetaGroupParameter
public import Bost.Almost.DeRhamCompactProduct
public import Bost.Almost.UnaugmentedCovariance
public import Bost.Almost.DeRhamContractionAbstract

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

omit [IsTopologicalGroup Q] in
theorem chartConjugation_one_at (T : X →L[ℂ] X) : φ (1:Q) T=T := by
  have h : C.chartAct t P (1:Q)=1 := ContinuousLinearMap.ext fun x =>
    Subtype.ext (C.pt_actAmb_one x.val)
  rw [C.chartConjugation_eq,inv_one,h,one_mul,mul_one]

omit [CompactSpace Z] in
include ha in
theorem correction_family_continuous :
    (Continuous fun z : Z × Q => φ z.2 (U z.1).val) ∧
    (Continuous fun z : Z × Q => φ z.2 (U z.1)⁻¹.val) ∧
    (Continuous fun z : Z × Q => φ z.2 (B z.1)) := by
  let A := C.ambientCorrectionParameters (t := t) (p := P) ENNReal.ofReal_ne_top n
  let f (z : Z × Q) : A × Q := (⟨a z.1,hA z.1⟩,z.2)
  have hf : Continuous f := ((ha.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  have h := C.correction_parameter_conjugation_continuous (t := t) (p := P) ENNReal.ofReal_ne_top n
  obtain ⟨h₁,h₂,h₃⟩ := h
  dsimp only at h₁ h₂
  have k₁ := h₁.comp hf
  have k₂ := h₂.comp hf
  have k₃ := h₃.comp hf
  dsimp only [Function.comp_def,f] at k₁ k₂ k₃
  exact ⟨k₁,k₂,k₃⟩

omit [CompactSpace Z] [IsTopologicalGroup Q] in
theorem correction_family_at_one {T : Z → X →L[ℂ] X}
    (hT : Continuous (fun z : Z × Q => φ z.2 (T z.1))) : Continuous T :=
  (hT.comp (continuous_id.prodMk (continuous_const (y := (1:Q))))).congr
    (fun z => C.chartConjugation_one_at t p (T z))

omit [IsTopologicalGroup Q] in
include ha hp hq hz in
theorem correctedProjection_parameter_continuous
    (hU : Continuous (fun z => (U z).val)) (hI : Continuous (fun z => (U z)⁻¹.val)) :
    Continuous (fun z : Z × Q => φ z.2 (Pc z.1)) := by
  have hℓ : Continuous fun z => (C.deRhamThetaAugCoeff (t := t) (p := P) (a z)).comp (U z).val :=
    (C.deRhamThetaAugCoeff_continuous a ha t p q hp hq hz).clm_comp hU
  have hv : Continuous fun z => (U z)⁻¹.val (C.deRhamThetaOne (a z) (hz z)) :=
    hI.clm_apply (C.deRhamThetaOne_continuous a ha t p hp hz)
  have hM : Continuous fun z : Z × Q => Real.exp (|t| * C.orbitLength z.2) := Real.continuous_exp.comp
    (continuous_const.mul (C.orbitLength.continuous_toFun.comp continuous_snd))
  have hA (z : Z × Q) : ‖C.chartAct t P z.2‖ ≤ Real.exp (|t| * C.orbitLength z.2) :=
    opNorm_le_bound _ (Real.exp_pos _).le (C.chartAct_norm t P z.2)
  have hD (z : Z × Q) : ‖C.chartAct t P z.2⁻¹‖ ≤ Real.exp (|t| * C.orbitLength z.2) := by
    have h : ‖C.chartAct t P z.2⁻¹‖ ≤ Real.exp (|t| * C.orbitLength z.2⁻¹) := hA (z.1,z.2⁻¹)
    rwa [C.orbitLength.inv] at h
  have hAs (x : X) : Continuous fun z : Z × Q => C.chartAct t P z.2 x :=
    (C.continuous_chartAct t P ENNReal.ofReal_ne_top x).comp continuous_snd
  have hDs (f : StrongDual ℂ X) : Continuous fun z : Z × Q => compactDualMap (C.chartAct t P z.2⁻¹) f := by
    obtain ⟨u,hu⟩ := C.formBilinear_surj (s := t) (p := P) (q := R) (ENNReal.one_lt_ofReal.mpr hp)
      ENNReal.ofReal_ne_top f
    refine ((C.formBilinear (s := t) (p := P) (q := R)).continuous.comp ((C.continuous_chartAct (-t) R ENNReal.ofReal_ne_top u).comp
      continuous_snd)).congr fun z => ?_
    apply ContinuousLinearMap.ext
    intro x
    exact (C.formBilinear_act z.2 u x).trans (congrArg (fun e : StrongDual ℂ X => e (C.chartAct t P z.2⁻¹ x)) hu)
  have h := contraction_projection_continuous (W := Z × Q) Prod.fst continuous_fst
    (fun z => C.chartAct t P z.2) (fun z => C.chartAct t P z.2⁻¹) (fun z => (U z)⁻¹.val) (fun z => (U z).val)
    (fun z => C.deRhamThetaAugCoeff (t := t) (p := P) (a z)) (fun z => C.deRhamThetaOne (a z) (hz z))
    (fun z => Real.exp (|t| * C.orbitLength z.2)) hM hA hD hAs hDs hℓ hv
  exact h.congr fun z => (C.chartConjugation_eq z.2 (Pc z.1)).symm

end Chart
end Bost.Lafforgue
