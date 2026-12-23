module

public import Bost.LocallyCompact.RegularRepresentation

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap
open scoped ENNReal

namespace Bost.Criterion.Haar

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (μ : Measure G) (U : G → H →L[ℂ] H)
  (hU : ∀ g x, ‖U g x‖ = ‖x‖) (hcont : ∀ x, Continuous fun g => U g x)


local notation "V" => Lp H 2 μ

include hU hcont in
theorem unitaryField_memLp (v : V) :
    MemLp (fun g => U g (v g)) 2 μ := by
  have hc : Continuous fun z : G × H => U z.1 z.2 :=
    continuous_prod_of_continuous_lipschitzWith' (fun z : G × H => U z.1 z.2) 1
      (fun g => (AddMonoidHomClass.isometry_of_norm (U g) (hU g)).lipschitzWith) hcont
  exact (Lp.memLp v).norm.mono' (hc.comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable v)))
    (ae_of_all _ fun g => (hU g (v g)).le)

def unitaryFieldFun (v : V) : V :=
  (unitaryField_memLp μ U hU hcont v).toLp fun g => U g (v g)

theorem unitaryFieldFun_ae (v : V) :
    (unitaryFieldFun μ U hU hcont v : G → H) =ᵐ[μ] fun g => U g (v g) :=
  MemLp.coeFn_toLp _

theorem unitaryFieldFun_norm (v : V) : ‖unitaryFieldFun μ U hU hcont v‖ = ‖v‖ := by
  apply le_antisymm
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [unitaryFieldFun_ae μ U hU hcont v] with g hg
    rw [hg,hU]
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [unitaryFieldFun_ae μ U hU hcont v] with g hg
    rw [hg,hU]

def unitaryFieldCLM : V →L[ℂ] V :=
  ({ toFun := unitaryFieldFun μ U hU hcont
     map_add' x y := by
       apply Lp.ext
       filter_upwards [unitaryFieldFun_ae μ U hU hcont (x+y),Lp.coeFn_add x y,
         Lp.coeFn_add (unitaryFieldFun μ U hU hcont x) (unitaryFieldFun μ U hU hcont y),
         unitaryFieldFun_ae μ U hU hcont x,unitaryFieldFun_ae μ U hU hcont y]
         with g h₁ h₂ h₃ h₄ h₅
       rw [h₁,h₂,h₃,Pi.add_apply,Pi.add_apply,h₄,h₅,map_add]
     map_smul' r x := by
       apply Lp.ext
       filter_upwards [unitaryFieldFun_ae μ U hU hcont (r • x),Lp.coeFn_smul r x,
         Lp.coeFn_smul r (unitaryFieldFun μ U hU hcont x),unitaryFieldFun_ae μ U hU hcont x]
         with g h₁ h₂ h₃ h₄
       simp only [RingHom.id_apply] at h₃ ⊢
       rw [h₁,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₄,map_smul] } : V →ₗ[ℂ] V).mkContinuous
    1 (fun v => by
      change ‖unitaryFieldFun μ U hU hcont v‖ ≤ 1 * ‖v‖
      rw [unitaryFieldFun_norm,one_mul])

section Iso

variable (T : G →* (H →L[ℂ] H)) (hT : ∀ g x, ‖T g x‖ = ‖x‖)
  (hc : ∀ x, Continuous fun g => T g x)

def unitaryFieldInverse : V →L[ℂ] V :=
  unitaryFieldCLM μ (fun g => T g⁻¹) (fun g => hT g⁻¹)
    (fun x => (hc x).comp continuous_inv)

theorem unitaryField_leftInverse :
    Function.LeftInverse (unitaryFieldInverse μ T hT hc) (unitaryFieldCLM μ T hT hc) := by
  intro v
  apply Lp.ext
  filter_upwards [unitaryFieldFun_ae μ T hT hc v,
    unitaryFieldFun_ae μ (fun g => T g⁻¹) (fun g => hT g⁻¹)
      (fun x => (hc x).comp continuous_inv) (unitaryFieldCLM μ T hT hc v)]
    with g hg hg'
  change unitaryFieldFun μ (fun g => T g⁻¹) (fun g => hT g⁻¹)
      (fun x => (hc x).comp continuous_inv) (unitaryFieldCLM μ T hT hc v) g = v g
  rw [hg']
  change T g⁻¹ (unitaryFieldFun μ T hT hc v g) = v g
  rw [hg,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]

theorem unitaryField_rightInverse :
    Function.RightInverse (unitaryFieldInverse μ T hT hc) (unitaryFieldCLM μ T hT hc) := by
  intro v
  apply Lp.ext
  filter_upwards [unitaryFieldFun_ae μ (fun g => T g⁻¹) (fun g => hT g⁻¹)
      (fun x => (hc x).comp continuous_inv) v,
    unitaryFieldFun_ae μ T hT hc (unitaryFieldInverse μ T hT hc v)]
    with g hg hg'
  change unitaryFieldFun μ T hT hc (unitaryFieldInverse μ T hT hc v) g = v g
  rw [hg']
  change T g (unitaryFieldFun μ (fun g => T g⁻¹) (fun g => hT g⁻¹)
      (fun x => (hc x).comp continuous_inv) v g) = v g
  rw [hg,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]

def unitaryFieldIso : V ≃ₗᵢ[ℂ] V where
  toLinearEquiv :=
    { (unitaryFieldCLM μ T hT hc).toLinearMap with
      invFun := unitaryFieldInverse μ T hT hc
      left_inv := unitaryField_leftInverse μ T hT hc
      right_inv := unitaryField_rightInverse μ T hT hc }
  norm_map' v := unitaryFieldFun_norm μ T hT hc v

theorem unitaryFieldIso_ae (v : V) :
    (unitaryFieldIso μ T hT hc v : G → H) =ᵐ[μ] fun g => T g (v g) :=
  unitaryFieldFun_ae μ T hT hc v

end Iso
end Bost.Criterion.Haar
