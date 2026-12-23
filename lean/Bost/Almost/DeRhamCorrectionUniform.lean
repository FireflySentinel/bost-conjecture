module

public import Bost.Almost.DeRhamCorrection

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)

set_option backward.isDefEq.respectTransparency false in
theorem exists_correction_step_bound (M : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (a t : ℝ) (p : ℝ≥0∞) (_ : Fact (1 ≤ p)) (hp : p ≠ ∞), |t| ≤ M →
      ‖((a:ℂ) • C.rhoWedgeGraph (t := t) (p := p))*C.localKGraph (s := t) hp‖ ≤ |a| *B ∧
      ‖((a:ℂ) • C.rhoWedgeOp t p)*C.KOp (s := t) hp‖ ≤ |a| *B := by
  let H := C.uniformLocalRawOpBounds M
  let K := H.choose
  let E := H.choose_spec.choose
  have hK := H.choose_spec.choose_spec.1
  have hE := H.choose_spec.choose_spec.2.1
  have hB := H.choose_spec.choose_spec.2.2
  let W := C.rhoWedgeBound
  let Wg := W*(1+W)
  let Kg := 1+E+2*K
  let B := 1+W*K+Wg*Kg
  have hW : 0 ≤ W := C.rhoWedgeBound_nonneg
  have hWg : 0 ≤ Wg := by dsimp [Wg]; positivity
  have hKg : 0 ≤ Kg := by dsimp [Kg]; positivity
  have hB₀ : 1 ≤ B := by dsimp [B]; nlinarith [mul_nonneg hW hK,mul_nonneg hWg hKg]
  refine ⟨B,hB₀,fun a t p inst hp ht => ?_⟩
  have hBounds := hB t p inst hp ht
  have hK' := hBounds.1
  have hE' := hBounds.2
  have hKg' : ‖C.localKGraph (s := t) hp‖ ≤ Kg := (C.localKGraph_norm hp).trans (by dsimp [Kg]; linarith)
  have hBg : Wg*Kg ≤ B := by dsimp [B]; nlinarith [mul_nonneg hW hK]
  have hBa : W*K ≤ B := by dsimp [B]; nlinarith [mul_nonneg hWg hKg]
  have hcG := norm_correction_step_bound (C.rhoWedgeGraph (t := t) (p := p)) (C.localKGraph (s := t) hp)
    a hWg C.rhoWedgeGraph_norm hKg'
  have hcA := norm_correction_step_bound (C.rhoWedgeOp t p) (C.KOp (s := t) hp) a hW C.rhoWedgeOp_norm hK'
  exact ⟨hcG.trans (mul_le_mul_of_nonneg_left hBg (abs_nonneg _)),
    hcA.trans (mul_le_mul_of_nonneg_left hBa (abs_nonneg _))⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_correction_step_count {M β : ℝ} (hβ : 0 ≤ β) :
    ∃ n : ℕ, 0 < n ∧ ∀ (a t : ℝ) (p : ℝ≥0∞) (_ : Fact (1 ≤ p)) (hp : p ≠ ∞), |t| ≤ M → |a| ≤ β →
      ‖((a/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t) (p := p)*C.localKGraph (s := t) hp‖ < 1 ∧
      ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1 := by
  let H := C.exists_correction_step_bound M
  let B := H.choose
  have hB := H.choose_spec.1
  have hNorm := H.choose_spec.2
  let Hn := exists_small_step hβ hB
  let n := Hn.choose
  have hn := Hn.choose_spec.1
  have hSmall := Hn.choose_spec.2
  refine ⟨n,hn,fun a t p inst hp ht ha => ?_⟩
  have hNorm' := hNorm (a/n) t p inst hp ht
  exact ⟨hNorm'.1.trans_lt (hSmall a ha),hNorm'.2.trans_lt (hSmall a ha)⟩

end Bost.Lafforgue.Chart
