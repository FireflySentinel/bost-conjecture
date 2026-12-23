module

public import Bost.LocallyCompact.HaarAssociativity

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.LocallyCompact

variable {G X Y Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (k : G → X →L[ℂ] Y →L[ℂ] Z)
    (F : Lp X 1 μ → Lp Y 1 μ → Lp Z 1 μ)
    (hF : ∀ x y, (F x y : G → Z)=ᵐ[μ] fun t => ∫ g, k g (x g) (y (g⁻¹*t)) ∂μ)
    (hI : ∀ (x : Lp X 1 μ) (y : Lp Y 1 μ), ∀ᵐ t ∂μ,
      Integrable (fun g => k g (x g) (y (g⁻¹*t))) μ)
    (hNorm : ∀ x y, ‖F x y‖ ≤ ‖x‖*‖y‖)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
    [IsScalarTower ℝ ℂ Z] [CompleteSpace Z] [μ.IsMulLeftInvariant] [SFinite μ] in
include hF hI in
theorem haarBilinear_left_add (x x' : Lp X 1 μ) (y : Lp Y 1 μ) :
    F (x+x') y=F x y+F x' y := by
  apply Lp.ext
  filter_upwards [hF (x+x') y,hF x y,hF x' y,Lp.coeFn_add (F x y) (F x' y),hI x y,hI x' y]
    with t h₀ h₁ h₂ h₃ hI₁ hI₂
  rw [h₀,h₃,Pi.add_apply,h₁,h₂,← integral_add hI₁ hI₂]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add x x'] with g hg
  rw [show (x+x') g=x g+x' g from hg,map_add,_root_.add_apply]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
    [CompleteSpace Z] [μ.IsMulLeftInvariant] [SFinite μ] in
include hF in
theorem haarBilinear_left_smul (r : ℂ) (x : Lp X 1 μ) (y : Lp Y 1 μ) :
    F (r • x) y=r • F x y := by
  apply Lp.ext
  filter_upwards [hF (r • x) y,hF x y,Lp.coeFn_smul r (F x y)] with t h₀ h₁ h₂
  rw [h₀,h₂]
  change (∫ g, k g ((r • x) g) (y (g⁻¹*t)) ∂μ)=r • F x y t
  rw [h₁,← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul r x] with g hg
  change k g ((r • x) g) (y (g⁻¹*t))=r • k g (x g) (y (g⁻¹*t))
  rw [show (r • x) g=r • x g from hg,map_smul,_root_.smul_apply]

def haarBilinearLeftCLM (y : Lp Y 1 μ) : Lp X 1 μ →L[ℂ] Lp Z 1 μ :=
  ({ toFun := fun x => F x y
     map_add' := fun x x' => haarBilinear_left_add μ k F hF hI x x' y
     map_smul' := fun r x => haarBilinear_left_smul μ k F hF r x y } : Lp X 1 μ →ₗ[ℂ] Lp Z 1 μ).mkContinuous
    ‖y‖ (fun x => (hNorm x y).trans_eq (mul_comm _ _))

omit [IsScalarTower ℝ ℂ Z] [CompleteSpace Z] in
include hF hI in
theorem haarBilinear_right_add (x : Lp X 1 μ) (y y' : Lp Y 1 μ) :
    F x (y+y')=F x y+F x y' := by
  apply Lp.ext
  filter_upwards [hF x (y+y'),hF x y,hF x y',Lp.coeFn_add (F x y) (F x y'),hI x y,hI x y']
    with t h₀ h₁ h₂ h₃ hI₁ hI₂
  rw [h₀,h₃,Pi.add_apply,h₁,h₂,← integral_add hI₁ hI₂]
  apply integral_congr_ae
  filter_upwards [((quasiMeasurePreserving_mul_right μ t).comp (quasiMeasurePreserving_inv μ)).ae
    (Lp.coeFn_add y y')] with g hg
  rw [show (y+y') (g⁻¹*t)=y (g⁻¹*t)+y' (g⁻¹*t) from hg,map_add]

omit [CompleteSpace Z] in
include hF in
theorem haarBilinear_right_smul (r : ℂ) (x : Lp X 1 μ) (y : Lp Y 1 μ) :
    F x (r • y)=r • F x y := by
  apply Lp.ext
  filter_upwards [hF x (r • y),hF x y,Lp.coeFn_smul r (F x y)] with t h₀ h₁ h₂
  rw [h₀,h₂]
  change (∫ g, k g (x g) ((r • y) (g⁻¹*t)) ∂μ)=r • F x y t
  rw [h₁,← integral_smul]
  apply integral_congr_ae
  filter_upwards [((quasiMeasurePreserving_mul_right μ t).comp (quasiMeasurePreserving_inv μ)).ae
    (Lp.coeFn_smul r y)] with g hg
  change k g (x g) ((r • y) (g⁻¹*t))=r • k g (x g) (y (g⁻¹*t))
  rw [show (r • y) (g⁻¹*t)=r • y (g⁻¹*t) from hg,map_smul]

def haarBilinearRightCLM (x : Lp X 1 μ) : Lp Y 1 μ →L[ℂ] Lp Z 1 μ :=
  ({ toFun := F x
     map_add' := haarBilinear_right_add μ k F hF hI x
     map_smul' := fun r y => haarBilinear_right_smul μ k F hF r x y } : Lp Y 1 μ →ₗ[ℂ] Lp Z 1 μ).mkContinuous
    ‖x‖ (hNorm x)

end Bost.LocallyCompact
