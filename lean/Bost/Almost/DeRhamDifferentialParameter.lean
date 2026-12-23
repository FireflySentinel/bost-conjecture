module

public import Bost.Almost.DeRhamDifferentialGroupDefect

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

theorem continuous_conj_varyingInv {Y X : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (φ : Y → (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X))
    (U : Y → (X →L[ℂ] X)ˣ) (hU : Continuous (fun z => φ z (U z).val)) :
    Continuous (fun z => φ z (U z)⁻¹.val) := by
  have h (z : Y) : Ring.inverse (φ z (U z).val) = φ z (U z)⁻¹.val :=
    Ring.inverse_unit (Units.map (φ z).toMonoidHom (U z))
  apply continuous_iff_continuousAt.mpr
  intro z
  have hi : ContinuousAt Ring.inverse (φ z (U z).val) :=
    NormedRing.inverse_continuousAt (Units.map (φ z).toMonoidHom (U z))
  have he : ContinuousAt (fun y => Ring.inverse (φ y (U y).val)) z :=
    ContinuousAt.comp (f := fun y => φ y (U y).val) (x := z) hi hU.continuousAt
  exact he.congr (Filter.Eventually.of_forall h)

theorem continuous_conj_varyingRemainder {Y X : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : Y → (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X))
    (S B : ℕ → Y → X →L[ℂ] X)
    (hS : ∀ j, Continuous (fun z => φ z (S j z)))
    (hB : ∀ j, Continuous (fun z => φ z (B j z))) (n : ℕ) :
    Continuous (fun z => φ z (differentialChange (fun j => S j z) n)) ∧
      Continuous (fun z => φ z (differentialRemainder (fun j => S j z) (fun j => B j z) n)) := by
  induction n with
  | zero =>
    simp only [differentialChange,differentialRemainder,map_one,map_zero]
    exact ⟨continuous_const,continuous_const⟩
  | succ n ih =>
    constructor
    · exact ((hS n).mul ih.1).congr (fun z => (map_mul (φ z) _ _).symm)
    · refine (((hS n).mul ih.2).add ((hB n).mul ih.1)).congr (fun z => ?_)
      simp only [differentialRemainder,Pi.add_apply,Pi.mul_apply,map_add,map_mul]

theorem continuous_conj_correction {Y X : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (φ : Y → (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X)) (w k e : X →L[ℂ] X) (δ : Y → ℂ) (n : ℕ)
    (h : ∀ z, ‖(δ z • w)*k‖ < 1) (hk : ∀ z, φ z k = k) (he : ∀ z, φ z e = e) (hδ : Continuous δ)
    (hW : Continuous fun z => φ z w) (B : ℕ → Y → X →L[ℂ] X)
    (hB : ∀ j z, B j z = (δ z • w)*(e-((j:ℂ)*δ z) • (w*k+k*w))) :
    let U (z : Y) := orderedStepUnits (fun _ => differentialStepUnit (δ z • w) k (h z)) n
    Continuous (fun z => φ z (U z).val) ∧ Continuous (fun z => φ z (U z)⁻¹.val) ∧
      Continuous (fun z => φ z ((U z)⁻¹.val*
        differentialRemainder (fun _ => (differentialStepUnit (δ z • w) k (h z)).val) (fun j => B j z) n)) := by
  intro U
  let S (z : Y) := (differentialStepUnit (δ z • w) k (h z)).val
  have hS : Continuous fun z => φ z (S z) := by
    have h₀ : Continuous fun z => (1 : X →L[ℂ] X)+(δ z • φ z w)*k :=
      continuous_const.add ((hδ.smul hW).mul continuous_const)
    refine h₀.congr (fun z => ?_)
    refine Eq.trans ?_ (congrArg (φ z) (differentialStepUnit_val (δ z • w) k (h z))).symm
    rw [map_add,map_one,map_mul,map_smul,hk]
  have hB' (j : ℕ) : Continuous fun z => φ z (B j z) := by
    have h₀ : Continuous fun z => (δ z • φ z w)*(e-((j:ℂ)*δ z) • (φ z w*k+k*φ z w)) :=
      (hδ.smul hW).mul (continuous_const.sub ((continuous_const.mul hδ).smul
        ((hW.mul continuous_const).add (continuous_const.mul hW))))
    refine h₀.congr (fun z => ?_)
    rw [hB]
    simp only [map_mul,map_sub,map_add,map_smul,hk,he]
  have hSR := continuous_conj_varyingRemainder φ (fun _ => S) B (fun _ => hS) hB' n
  have hU : Continuous fun z => φ z (U z).val := by
    simpa only [U,orderedStepUnits_val] using hSR.1
  have hInv := continuous_conj_varyingInv φ U hU
  exact ⟨hU,hInv,(hInv.mul hSR.2).congr (fun z => (map_mul (φ z) _ _).symm)⟩

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MulAction Q V] (C : Chart V Q) {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (n : ℕ)

local notation "Y" => C.wLp t p
local notation "w" => C.rhoWedgeOp t p
local notation "k" => C.KOp (s := t) hp
local notation "E" => C.EOp (s := t) hp
local notation "φ" => C.chartConjugation (s := t) (p := p)

def ambientCorrectionParameters : Set ℝ :=
  {a | ‖((a/n:ℝ):ℂ) • w*k‖ < 1}

local notation "A" => C.ambientCorrectionParameters (t := t) hp n

local instance : CompleteSpace (Y →L[ℂ] Y) := correction_clmComplete

theorem correction_parameter_conjugation_continuous :
    let U (z : A × Q) := C.deRhamCorrectionAmbient (t := t) hp z.1.val n z.1.property
    Continuous (fun z => φ z.2 (U z).val) ∧
      Continuous (fun z => φ z.2 (U z)⁻¹.val) ∧
      Continuous (fun z : A × Q => φ z.2 (C.deRhamCorrectedT hp z.1.val n z.1.property)) := by
  let δ (z : A × Q) := ((z.1.val/(n:ℝ):ℝ):ℂ)
  have hδ : Continuous δ :=
    Complex.continuous_ofReal.comp ((continuous_subtype_val.comp continuous_fst).div_const _)
  have hW : Continuous fun z : A × Q => φ z.2 w :=
    (C.chartConjugation_W_continuous (s := t) (p := p)).comp continuous_snd
  have hB (j : ℕ) (z : A × Q) : C.correctionStepAmbientB (t := t) (p := p) hp z.1.val n j =
      (δ z • w)*(E-((j:ℂ)*δ z) • (w*k+k*w)) := by
    have hc : ((j:ℂ)*δ z) = (((j:ℝ)*(z.1.val/n):ℝ):ℂ) := by
      simp only [δ,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [hc]
    delta correctionStepAmbientB correctionStepAmbientM
    rfl
  exact continuous_conj_correction (fun z : A × Q => φ z.2) w k E δ n (fun z => z.1.property)
    (fun z => C.chartConjugation_K hp z.2) (fun z => C.chartConjugation_E hp z.2) hδ hW
    (fun j z => C.correctionStepAmbientB (t := t) (p := p) hp z.1.val n j) hB

end Chart

end Bost.Lafforgue
