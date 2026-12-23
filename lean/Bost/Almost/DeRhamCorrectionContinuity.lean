module

public import Bost.Almost.DeRhamDeltaContinuity
public import Bost.Almost.DeRhamCorrectedCycleDBasic

@[expose] public section
noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal
namespace Bost.Lafforgue

section Continuity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Q : Type*} [TopologicalSpace Q]

theorem continuous_conj_change (φ : Q → (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X))
    (S : ℕ → X →L[ℂ] X) (hS : ∀ j, Continuous (fun g => φ g (S j))) (n : ℕ) :
    Continuous (fun g => φ g (differentialChange S n)) := by
  induction n with
  | zero => simpa only [differentialChange,map_one] using (continuous_const : Continuous (fun _ : Q => (1 : X →L[ℂ] X)))
  | succ n ih =>
    exact ((hS n).mul ih).congr (fun g => (map_mul (φ g) (S n) (differentialChange S n)).symm)

theorem continuous_conj_remainder (φ : Q → (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X))
    (S B : ℕ → X →L[ℂ] X) (hS : ∀ j, Continuous (fun g => φ g (S j)))
    (hB : ∀ j, Continuous (fun g => φ g (B j))) (n : ℕ) :
    Continuous (fun g => φ g (differentialRemainder S B n)) := by
  induction n with
  | zero => simpa only [differentialRemainder,map_zero] using (continuous_const : Continuous (fun _ : Q => (0 : X →L[ℂ] X)))
  | succ n ih =>
    refine (((hS n).mul ih).add ((hB n).mul (continuous_conj_change φ S hS n))).congr (fun g => ?_)
    change φ g (S n) * φ g (differentialRemainder S B n) + φ g (B n) * φ g (differentialChange S n) =
      φ g (S n*differentialRemainder S B n+B n*differentialChange S n)
    rw [map_add,map_mul,map_mul]

theorem continuous_conj_orderedUnits (φ : Q → (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X))
    (S : ℕ → (X →L[ℂ] X)ˣ) (hS : ∀ j, Continuous (fun g => φ g (S j).val)) (n : ℕ) :
    Continuous (fun g => φ g (orderedStepUnits S n).val) := by
  simp only [orderedStepUnits_val]
  exact continuous_conj_change φ (fun j => (S j).val) hS n

theorem continuous_conj_units_inv [CompleteSpace X] (φ : Q → (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X))
    (U : (X →L[ℂ] X)ˣ) (hU : Continuous (fun g => φ g U.val)) :
    Continuous (fun g => φ g U⁻¹.val) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  have h₀ : ContinuousAt Ring.inverse (φ g U.val) :=
    NormedRing.inverse_continuousAt (Units.map (φ g).toMonoidHom U)
  have h₁ : ContinuousAt (fun z : Q => φ z U.val) g := hU.continuousAt
  have h : Tendsto (Ring.inverse ∘ fun z : Q => φ z U.val) (𝓝 g) (𝓝 (Ring.inverse (φ g U.val))) :=
    (show Tendsto Ring.inverse (𝓝 (φ g U.val)) (𝓝 (Ring.inverse (φ g U.val))) from h₀).comp h₁
  have he (z : Q) : Ring.inverse (φ z U.val)=φ z U⁻¹.val :=
    Ring.inverse_unit (Units.map (φ z).toMonoidHom U)
  have h' : Tendsto (fun z : Q => Ring.inverse (φ z U.val)) (𝓝 g) (𝓝 (Ring.inverse (φ g U.val))) := h
  rw [he g] at h'
  exact h'.congr' (Eventually.of_forall he)


theorem continuous_conj_step_aux (φ : Q → (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X))
    (S K : X →L[ℂ] X) (a : ℂ) (δ : Q → X →L[ℂ] X)
    (hδ : Continuous δ) (hS : ∀ g, φ g S=S+a • (δ g*K)) : Continuous (fun g => φ g S) :=
  ((continuous_const (y := S)).add ((hδ.mul (continuous_const (y := K))).const_smul a)).congr
    (fun g => (hS g).symm)

theorem continuous_conj_B_aux (φ : Q → (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X))
    (W K E : X →L[ℂ] X) (b c : ℂ)
    (hW : Continuous (fun g => φ g W)) (hK : ∀ g, φ g K=K) (hE : ∀ g, φ g E=E) :
    Continuous (fun g => φ g ((b • W)*(E-c • (W*K+K*W)))) := by
  have h := (hW.const_smul b).mul
    ((continuous_const (y := E)).sub (((hW.mul (continuous_const (y := K))).add
      ((continuous_const (y := K)).mul hW)).const_smul c))
  refine h.congr fun g => ?_
  simp only [map_mul,map_smul,map_sub,map_add,hK,hE]
  rfl

theorem continuous_conj_mul_aux (φ : Q → (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X)) (U R : X →L[ℂ] X)
    (hU : Continuous (fun g => φ g U)) (hR : Continuous (fun g => φ g R)) :
    Continuous (fun g => φ g (U*R)) :=
  (hU.mul hR).congr (fun g => (map_mul (φ g) U R).symm)

end Continuity

namespace Chart


variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [MulAction Q V] (C : Chart V Q)
    {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "Y" => C.wLp s p
local notation "φ" => C.chartConjugation (s := s) (p := p)
local notation "w" => C.rhoWedgeOp s p
local notation "δ" => C.deltaWedgeOp (s := s) (p := p)

variable (hp : p ≠ ∞)

local notation "k" => C.KOp (s := s) hp

theorem correctionStep_groupContinuous (a : ℝ) (hA : ‖((a:ℂ) • w)*k‖ < 1) :
    Continuous (fun g : Q => φ g (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp a hA).val) :=
  continuous_conj_step_aux φ (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp a hA).val k (a:ℂ) δ
    (C.deltaWedgeOp_continuous (s := s) (p := p))
    (fun g => C.chartConjugation_correctionStep (s := s) (p := p) hp g a hA)



theorem deRhamCorrectionAmbient_groupContinuous (a : ℝ) (n : ℕ) (hA : ‖(((a/n:ℝ):ℂ) • w)*k‖ < 1) :
    Continuous (fun g : Q => φ g (C.deRhamCorrectionAmbient (t := s) (p := p) hp a n hA).val) :=
  continuous_conj_orderedUnits φ (fun _ => C.deRhamCorrectionAmbientStep (t := s) (p := p) hp (a/n) hA)
    (fun _ => C.correctionStep_groupContinuous (s := s) (p := p) hp (a/n) hA) n

theorem deRhamCorrectionAmbient_inv_groupContinuous (a : ℝ) (n : ℕ) (hA : ‖(((a/n:ℝ):ℂ) • w)*k‖ < 1) :
    Continuous (fun g : Q => φ g (C.deRhamCorrectionAmbient (t := s) (p := p) hp a n hA)⁻¹.val) :=
  continuous_conj_units_inv φ (C.deRhamCorrectionAmbient (t := s) (p := p) hp a n hA)
    (C.deRhamCorrectionAmbient_groupContinuous (s := s) (p := p) hp a n hA)

theorem chartConjugation_W_continuous : Continuous (fun g : Q => φ g w) :=
  (continuous_const.add (C.deltaWedgeOp_continuous (s := s) (p := p))).congr (fun g => (C.chartConjugation_W (s := s) (p := p) g).symm)

theorem correctionStepAmbientB_groupContinuous (a : ℝ) (n j : ℕ) :
    Continuous (fun g : Q => φ g (C.correctionStepAmbientB (t := s) (p := p) hp a n j)) :=
  continuous_conj_B_aux φ w k (C.EOp (s := s) hp) ((a/n:ℝ):ℂ) (((j:ℝ)*(a/n):ℝ):ℂ)
    (C.chartConjugation_W_continuous (s := s) (p := p))
    (fun g => C.chartConjugation_K (s := s) (p := p) hp g)
    (fun g => C.chartConjugation_E (s := s) (p := p) hp g)

theorem deRhamCorrectedRemainder_groupContinuous (a : ℝ) (n : ℕ) (hA : ‖(((a/n:ℝ):ℂ) • w)*k‖ < 1) :
    Continuous (fun g : Q => φ g (differentialRemainder (fun _ => (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp (a/n) hA).val)
      (C.correctionStepAmbientB (t := s) (p := p) hp a n) n)) :=
  continuous_conj_remainder φ (fun _ => (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp (a/n) hA).val)
    (C.correctionStepAmbientB (t := s) (p := p) hp a n)
    (fun _ => C.correctionStep_groupContinuous (s := s) (p := p) hp (a/n) hA)
    (C.correctionStepAmbientB_groupContinuous (s := s) (p := p) hp a n) n

theorem deRhamCorrectedT_groupContinuous (a : ℝ) (n : ℕ) (hA : ‖(((a/n:ℝ):ℂ) • w)*k‖ < 1) : Continuous (fun g : Q => φ g (C.deRhamCorrectedT (t := s) (p := p) hp a n hA)) :=
  continuous_conj_mul_aux φ (C.deRhamCorrectionAmbient (t := s) (p := p) hp a n hA)⁻¹.val
    (differentialRemainder (fun _ => (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp (a/n) hA).val)
      (C.correctionStepAmbientB (t := s) (p := p) hp a n) n)
    (C.deRhamCorrectionAmbient_inv_groupContinuous (s := s) (p := p) hp a n hA)
    (C.deRhamCorrectedRemainder_groupContinuous (s := s) (p := p) hp a n hA)

end Chart

end Bost.Lafforgue
