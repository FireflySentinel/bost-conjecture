module

public import Bost.Almost.DiracPhaseCompact
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T) {X : Type*} [TopologicalSpace X]

theorem continuous_transformed_phase
    (φ : X → (E →L[ℂ] E) ≃⋆ₐ[ℂ] (E →L[ℂ] E))
    (hgap : ‖res hT-kernelProjection hT‖ < 1)
    (hB : Continuous fun x => φ x (btr hT))
    (hP : Continuous fun x => φ x (kernelProjection hT)) :
    Continuous (fun x => φ x (phase hT)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact (continuous_const (y := (0 : E →L[ℂ] E))).congr fun _ => Subsingleton.elim _ _
  let R := res hT-kernelProjection hT
  let B := btr hT
  let f (r : ℝ) := (Real.sqrt (1-r))⁻¹
  have hR : IsSelfAdjoint R := (isSelfAdjoint_res hT).sub (kernelProjection_isSelfAdjoint hT)
  have hRB : R = 1-B*B-kernelProjection hT := by dsimp only [R,B]; rw [btr_mul_btr,sub_sub_cancel]
  have hRC : Continuous fun x => φ x R := by
    simp only [hRB,_root_.map_sub,map_one,map_mul]
    exact (continuous_const.sub (hB.mul hB)).sub hP
  have hRS (x) : IsSelfAdjoint (φ x R) := by
    show star (φ x R) = φ x R
    rw [← map_star,hR.star_eq]
  let σ := Icc (-‖R‖) ‖R‖
  have hσ (x : X) : spectrum ℝ (φ x R) ⊆ σ := by
    intro r hr
    apply abs_le.mp
    rw [← Real.norm_eq_abs, ← NonUnitalStarAlgHom.norm_map (φ x) (φ x).injective R]
    exact spectrum.norm_le_norm_of_mem hr
  have hσ₀ : spectrum ℝ R ⊆ σ := by
    intro r hr
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact spectrum.norm_le_norm_of_mem hr
  have hfσ : ContinuousOn f σ := (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
    fun r hr => (Real.sqrt_pos.2 (sub_pos.2 (hr.2.trans_lt hgap))).ne'
  have hF := Continuous.cfc' isCompact_Icc f hRC hσ hfσ hRS
  have hEq (x : X) : φ x (phase hT) = φ x B * cfc f (φ x R) := by
    change φ x (B * cfc f R) = _
    rw [map_mul, StarAlgHomClass.map_cfc (φ x) f R (hfσ.mono hσ₀)
      (NonUnitalStarAlgHom.isometry (φ x) (φ x).injective).continuous hR (hRS x)]
  exact (hB.mul hF).congr fun x => (hEq x).symm

end Bost.Lafforgue.Dirac
