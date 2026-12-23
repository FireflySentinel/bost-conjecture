module

public import Bost.Amenable.HigsonKasparovExcitedOrigin
public import Bost.Amenable.HigsonKasparovExcitedGap

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap InnerProductSpace Metric
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace unitInterval

namespace Bost.Amenable.HigsonKasparov

open FockSpace ContinuousField

abbrev OriginNormal (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  ↥(affineOriginStage H).val.directionᗮ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H)

def excitedPoint (l : I) (s : OpenTime) :
    C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] C₀(ℝ, Fock (OriginNormal H) →L[ℂ] Fock (OriginNormal H)) :=
  if 0 < (l : ℝ) then
    OddTransform.excitedHom
      ((normalWeight h (affineOriginStage H)).perturb (Real.sqrt s / l) s).oddTransform_isVacuum
      FockSpace.norm_vacuum
  else 0

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedPoint_of_pos {l : I} (hl : 0 < (l : ℝ)) (s : OpenTime) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    excitedPoint h l s g x =
      ((normalWeight h (affineOriginStage H)).perturb
          (Real.sqrt s / l) s).oddTransform.fieldHom g x *
        (1 - rankOne ℂ FockSpace.vacuum FockSpace.vacuum) := by
  rw [excitedPoint, ite_eq_left hl]
  rfl

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedPoint_of_not_pos {l : I} (hl : ¬0 < (l : ℝ)) (s : OpenTime) (g : C₀(ℝ, ℂ))
    (x : ℝ) : excitedPoint h l s g x = 0 := by
  rw [excitedPoint, ite_eq_right hl]
  rfl

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedPoint_zero (s : OpenTime) (g : C₀(ℝ, ℂ)) (x : ℝ) : excitedPoint h 0 s g x = 0 :=
  excitedPoint_of_not_pos h (lt_irrefl (0 : ℝ)) s g x

omit [TopologicalSpace.SeparableSpace H] in
theorem norm_excitedPoint_le (l : I) (s : OpenTime) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    ‖excitedPoint h l s g x‖ ≤ ‖g‖ := by
  refine le_trans ?_ (NonUnitalStarAlgHom.norm_apply_le (excitedPoint h l s) g)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (excitedPoint h l s g).toBCF.norm_coe_le_norm x

omit [TopologicalSpace.SeparableSpace H] in
theorem exists_norm_excitedPoint_le (g : C₀(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (l : I) (s : OpenTime) (x : ℝ),
      R * (l : ℝ) ≤ Real.sqrt s ∨ R ≤ |x| → ‖excitedPoint h l s g x‖ ≤ ε := by
  have hz : ∀ᶠ μ in cocompact ℝ, ‖g μ‖ ≤ ε := by
    have hg := (ZeroAtInftyContinuousMapClass.zero_at_infty g).norm
    rw [norm_zero] at hg
    exact hg.eventually (eventually_le_nhds hε)
  obtain ⟨K, hK, hKg⟩ := mem_cocompact.mp hz
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hbig (μ : ℝ) (hμ : max R 0 + 1 ≤ |μ|) : ‖g μ‖ ≤ ε := by
    refine hKg fun hμK => ?_
    have h₁ := hR μ hμK
    rw [Real.norm_eq_abs] at h₁
    linarith [le_max_left R 0]
  refine ⟨max R 0 + 1, by positivity, fun l s x hx => ?_⟩
  by_cases hl : 0 < (l : ℝ)
  swap
  · rw [excitedPoint_of_not_pos h hl, norm_zero]
    exact hε.le
  have hr : 0 ≤ Real.sqrt s / l := div_nonneg (Real.sqrt_nonneg _) hl.le
  rw [excitedPoint, ite_eq_left hl]
  refine ((normalWeight h (affineOriginStage H)).perturb
    (Real.sqrt s / l) s).norm_excitedHom_le g x hr hε.le (fun i => ?_) fun μ h₁ h₂ => ?_
  · exact (normalWeight h (affineOriginStage H)).le_abs_perturb_weight
      (normalWeight_nonneg h _) (div_pos (Real.sqrt_pos.mpr s.property.1) hl) s.property.1 i
  · refine hbig μ (hx.elim (fun hx => ?_) fun hx => hx.trans h₂)
    exact ((le_div_iff₀ hl).mpr hx).trans h₁

end Bost.Amenable.HigsonKasparov
