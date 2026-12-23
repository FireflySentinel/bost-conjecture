module

public import Bost.LocallyCompact.HaarModular

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
open Filter Set MeasureTheory MeasureTheory.Measure Topology

namespace Bost.LocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

def modularDensity (g : G) : ℝ≥0∞ := (modularCharacter g : ℝ≥0)

theorem measurable_modularDensity : Measurable (modularDensity (G := G)) :=
  ENNReal.continuous_coe.measurable.comp (continuous_modularCharacter (haar (G := G))).measurable

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem modularDensity_inv_mul (g : G) : modularDensity g⁻¹ * modularDensity g = 1 := by
  simp only [modularDensity, ← ENNReal.coe_mul, ← map_mul, inv_mul_cancel, map_one, ENNReal.coe_one]

omit [T2Space G] [SecondCountableTopology G] [SFinite μ] in
theorem lintegral_comp_mulRight (p : G → ℝ≥0∞) (hp : Measurable p) (g : G) :
    (∫⁻ y, p (y * g) ∂μ) = modularDensity g * ∫⁻ y, p y ∂μ := by
  rw [← lintegral_map hp (measurable_mul_const g), map_right_mul_eq_modularCharacterFun_smul,
    lintegral_smul_measure]
  rfl

theorem map_inv_eq_withDensity_modular :
    μ.map (fun g : G => g⁻¹) = μ.withDensity modularDensity := by
  apply Measure.ext_of_lintegral
  intro q hq
  rw [lintegral_map hq measurable_inv,
    lintegral_withDensity_eq_lintegral_mul μ measurable_modularDensity hq]
  obtain ⟨K,hK,h1⟩ := exists_compact_mem_nhds (1 : G)
  let p := K.indicator (fun _ : G => (1 : ℝ≥0∞))
  have hp : Measurable p := measurable_const.indicator hK.isClosed.measurableSet
  let m := ∫⁻ y, p y ∂μ
  have hm : m = μ K := lintegral_indicator_one hK.isClosed.measurableSet
  have hm0 : m ≠ 0 := hm ▸ (measure_pos_of_mem_nhds (μ := μ) h1).ne'
  have hmTop : m ≠ ∞ := hm ▸ (hK.measure_lt_top (μ := μ)).ne
  let F (z : G × G) : ℝ≥0∞ := (modularDensity z.2 * q z.2) * p z.1
  have hF : Measurable F := ((measurable_modularDensity.comp measurable_snd).mul
    (hq.comp measurable_snd)).mul (hp.comp measurable_fst)
  have hS := measurePreserving_mul_prod_inv μ μ
  have hshear : (∫⁻ z, F (z.2 * z.1, z.1⁻¹) ∂μ.prod μ) = ∫⁻ z, F z ∂μ.prod μ := by
    rw [← lintegral_map hF hS.measurable, hS.map_eq]
  have hL : (∫⁻ z, F (z.2 * z.1, z.1⁻¹) ∂μ.prod μ) = (∫⁻ g, q g⁻¹ ∂μ) * m := by
    rw [lintegral_prod (fun z : G × G => F (z.2 * z.1, z.1⁻¹))
      ((hF.comp hS.measurable).aemeasurable)]
    have h (x : G) : (∫⁻ y, F (y * x, x⁻¹) ∂μ) = q x⁻¹ * m := by
      simp only [F]
      have hpX : Measurable (fun y => p (y * x)) := hp.comp (measurable_mul_const x)
      rw [lintegral_const_mul _ hpX, lintegral_comp_mulRight μ p hp]
      calc
        modularDensity x⁻¹ * q x⁻¹ * (modularDensity x * ∫⁻ y, p y ∂μ) =
            (modularDensity x⁻¹ * modularDensity x) * (q x⁻¹ * m) := by dsimp only [m]; ac_rfl
        _ = _ := by rw [modularDensity_inv_mul, one_mul]
    simp_rw [h]
    exact lintegral_mul_const m (hq.comp measurable_inv)
  have hR : (∫⁻ z, F z ∂μ.prod μ) = (∫⁻ g, modularDensity g * q g ∂μ) * m := by
    simp only [F, mul_comm (_ * _) (p _)]
    have hmq : Measurable (fun g => modularDensity g * q g) := measurable_modularDensity.mul hq
    rw [lintegral_prod_mul hp.aemeasurable hmq.aemeasurable, mul_comm]
  rw [hL, hR] at hshear
  exact (ENNReal.mul_left_inj hm0 hmTop).mp hshear

theorem quasiMeasurePreserving_inv_haar : QuasiMeasurePreserving (fun g : G => g⁻¹) μ μ :=
  ⟨measurable_inv, by
    rw [map_inv_eq_withDensity_modular μ]
    exact withDensity_absolutelyContinuous μ modularDensity⟩

theorem lintegral_modular_mul_comp_inv {q : G → ℝ≥0∞} (hq : AEMeasurable q μ) :
    (∫⁻ g, modularDensity g * q g⁻¹ ∂μ) = ∫⁻ g, q g ∂μ := by
  let f (g : G) := modularDensity g⁻¹ * q g
  have hf : AEMeasurable f μ := (measurable_modularDensity.comp measurable_inv).aemeasurable.mul hq
  calc
    (∫⁻ g, modularDensity g * q g⁻¹ ∂μ) = ∫⁻ g, f g⁻¹ ∂μ := by simp [f]
    _ = ∫⁻ g, f g ∂(μ.map fun g : G => g⁻¹) :=
      ((MeasurableEquiv.inv G).measurableEmbedding.lintegral_map f).symm
    _ = ∫⁻ g, q g ∂μ := by
      rw [map_inv_eq_withDensity_modular μ, lintegral_withDensity_eq_lintegral_mul₀
        measurable_modularDensity.aemeasurable hf]
      apply lintegral_congr
      intro g
      change modularDensity g * (modularDensity g⁻¹ * q g) = q g
      rw [← mul_assoc, mul_comm (modularDensity g), modularDensity_inv_mul, one_mul]

end Bost.LocallyCompact
