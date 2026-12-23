module

public import Bost.LocallyCompact.KasparovCycle
public import Bost.LocallyCompact.HaarCrossedProduct
public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap
open scoped Topology ENNReal

namespace Bost.Analytic.EquivariantHilbertModule

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NonUnitalNormedRing B]
    [NormedSpace 𝕜 B] [NormedSpace ℝ B] [CompleteSpace B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    {β : IsometricAction 𝕜 G B} [β.StronglyContinuous] (E : EquivariantHilbertModule β)
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

def haarRightProductKernel (x : G → E.hilbert.V) (b : G → B) (z : G × G) : E.hilbert.V :=
  E.hilbert.right (β z.1 (b z.2)) (x z.1)

def haarRightKernel (x : G → E.hilbert.V) (b : G → B) (z : G × G) : E.hilbert.V :=
  E.haarRightProductKernel x b (z.1, z.1⁻¹ * z.2)

omit [NormedSpace ℝ B] [CompleteSpace B] [StarModule 𝕜 B] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ 𝕜 E.hilbert.V] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem integrable_haarRightProductKernel {x : G → E.hilbert.V} {b : G → B}
    (hx : Integrable x μ) (hb : Integrable b μ) : Integrable (E.haarRightProductKernel x b) (μ.prod μ) := by
  have hfst : AEStronglyMeasurable (fun z : G × G => z.1) (μ.prod μ) := measurable_fst.aestronglyMeasurable
  have hx' := hx.aestronglyMeasurable.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_fst
  have hb' := hb.aestronglyMeasurable.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_snd
  have hb'' := β.continuous_uncurry.comp_aestronglyMeasurable (hfst.prodMk hb')
  have hcont : Continuous fun z : B × E.hilbert.V => E.hilbert.right z.1 z.2 :=
    (E.hilbert.right.continuous.comp continuous_fst).clm_apply continuous_snd
  refine (hx.norm.mul_prod hb.norm).mono' (hcont.comp_aestronglyMeasurable (hb''.prodMk hx')) (ae_of_all _ fun z => ?_)
  change ‖E.hilbert.right (β z.1 (b z.2)) (x z.1)‖ ≤ ‖x z.1‖ * ‖b z.2‖
  rw [mul_comm]
  exact (E.hilbert.right_bound _ _).trans_eq (congrArg (· * ‖x z.1‖) (β.norm_apply z.1 _))

omit [NormedSpace ℝ B] [CompleteSpace B] [StarModule 𝕜 B] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem integrable_haarRightKernel {x : G → E.hilbert.V} {b : G → B}
    (hx : Integrable x μ) (hb : Integrable b μ) : Integrable (E.haarRightKernel x b) (μ.prod μ) :=
  (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable (E.integrable_haarRightProductKernel μ hx hb)

def haarRight (x : G → E.hilbert.V) (b : G → B) (h : G) : E.hilbert.V :=
  ∫ g, E.haarRightKernel x b (g,h) ∂μ

omit [NormedSpace ℝ B] [CompleteSpace B] [StarModule 𝕜 B] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem integrable_haarRight {x : G → E.hilbert.V} {b : G → B}
    (hx : Integrable x μ) (hb : Integrable b μ) : Integrable (E.haarRight μ x b) μ :=
  (E.integrable_haarRightKernel μ hx hb).integral_prod_right

omit [NormedSpace ℝ B] [CompleteSpace B] [StarModule 𝕜 B] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem norm_haarRight_le {x : G → E.hilbert.V} {b : G → B} (hx : Integrable x μ) (hb : Integrable b μ) :
    (∫ h, ‖E.haarRight μ x b h‖ ∂μ) ≤ (∫ g, ‖x g‖ ∂μ) * (∫ g, ‖b g‖ ∂μ) := by
  have hi := E.integrable_haarRightKernel μ hx hb
  calc
    _ ≤ ∫ h, ∫ g, ‖E.haarRightKernel x b (g,h)‖ ∂μ ∂μ := integral_mono
      (E.integrable_haarRight μ hx hb).norm hi.norm.integral_prod_right (fun h => norm_integral_le_integral_norm _)
    _ = ∫ z, ‖E.haarRightKernel x b z‖ ∂μ.prod μ := (integral_prod_symm _ hi.norm).symm
    _ = ∫ z, ‖E.haarRightProductKernel x b z‖ ∂μ.prod μ :=
      (measurePreserving_prod_inv_mul μ μ).integral_comp
        (MeasurableEquiv.shearMulRight G).symm.measurableEmbedding (fun z => ‖E.haarRightProductKernel x b z‖)
    _ ≤ ∫ z : G × G, ‖x z.1‖ * ‖b z.2‖ ∂μ.prod μ :=
      integral_mono (E.integrable_haarRightProductKernel μ hx hb).norm (hx.norm.mul_prod hb.norm) (fun z => by
        change ‖E.hilbert.right (β z.1 (b z.2)) (x z.1)‖ ≤ _
        rw [mul_comm]
        exact (E.hilbert.right_bound _ _).trans_eq (congrArg (· * ‖x z.1‖) (β.norm_apply z.1 _)))
    _ = _ := integral_prod_mul (μ := μ) (ν := μ) (fun g => ‖x g‖) (fun g => ‖b g‖)

def haarPairingProductKernel (x y : G → E.hilbert.V) (z : G × G) : B :=
  β z.1⁻¹ (E.hilbert.inner (x z.1) (y z.2))

def haarPairingKernel (x y : G → E.hilbert.V) (z : G × G) : B :=
  E.haarPairingProductKernel x y (z.1, z.1 * z.2)

omit [NormedSpace ℝ B] [CompleteSpace B] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ 𝕜 E.hilbert.V] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem integrable_haarPairingProductKernel {x y : G → E.hilbert.V}
    (hx : Integrable x μ) (hy : Integrable y μ) : Integrable (E.haarPairingProductKernel x y) (μ.prod μ) := by
  have hfst : AEStronglyMeasurable (fun z : G × G => z.1⁻¹) (μ.prod μ) := measurable_fst.inv.aestronglyMeasurable
  have hx' := hx.aestronglyMeasurable.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_fst
  have hy' := hy.aestronglyMeasurable.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_snd
  have hxy := E.hilbert.continuous_pairing.comp_aestronglyMeasurable (hx'.prodMk hy')
  refine (hx.norm.mul_prod hy.norm).mono' (β.continuous_uncurry.comp_aestronglyMeasurable (hfst.prodMk hxy))
    (ae_of_all _ fun z => ?_)
  change ‖β z.1⁻¹ (E.hilbert.inner (x z.1) (y z.2))‖ ≤ _
  rw [β.norm_apply]
  exact E.hilbert.inner_bound _ _

omit [NormedSpace ℝ B] [CompleteSpace B] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem integrable_haarPairingKernel {x y : G → E.hilbert.V} (hx : Integrable x μ) (hy : Integrable y μ) :
    Integrable (E.haarPairingKernel x y) (μ.prod μ) :=
  (measurePreserving_prod_mul μ μ).integrable_comp_of_integrable (E.integrable_haarPairingProductKernel μ hx hy)

def haarPairing (x y : G → E.hilbert.V) (h : G) : B :=
  ∫ g, E.haarPairingKernel x y (g,h) ∂μ

omit [CompleteSpace B] [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem integrable_haarPairing {x y : G → E.hilbert.V} (hx : Integrable x μ) (hy : Integrable y μ) :
    Integrable (E.haarPairing μ x y) μ :=
  (E.integrable_haarPairingKernel μ hx hy).integral_prod_right

omit [CompleteSpace B] [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem norm_haarPairing_le {x y : G → E.hilbert.V} (hx : Integrable x μ) (hy : Integrable y μ) :
    (∫ h, ‖E.haarPairing μ x y h‖ ∂μ) ≤ (∫ g, ‖x g‖ ∂μ) * (∫ g, ‖y g‖ ∂μ) := by
  have hi := E.integrable_haarPairingKernel μ hx hy
  calc
    _ ≤ ∫ h, ∫ g, ‖E.haarPairingKernel x y (g,h)‖ ∂μ ∂μ := integral_mono
      (E.integrable_haarPairing μ hx hy).norm hi.norm.integral_prod_right (fun h => norm_integral_le_integral_norm _)
    _ = ∫ z, ‖E.haarPairingKernel x y z‖ ∂μ.prod μ := (integral_prod_symm _ hi.norm).symm
    _ = ∫ z, ‖E.haarPairingProductKernel x y z‖ ∂μ.prod μ :=
      (measurePreserving_prod_mul μ μ).integral_comp (MeasurableEquiv.shearMulRight G).measurableEmbedding
        (fun z => ‖E.haarPairingProductKernel x y z‖)
    _ ≤ ∫ z : G × G, ‖x z.1‖ * ‖y z.2‖ ∂μ.prod μ :=
      integral_mono (E.integrable_haarPairingProductKernel μ hx hy).norm (hx.norm.mul_prod hy.norm) (fun z => by
        change ‖β z.1⁻¹ (E.hilbert.inner (x z.1) (y z.2))‖ ≤ _
        rw [β.norm_apply]
        exact E.hilbert.inner_bound _ _)
    _ = _ := integral_prod_mul (μ := μ) (ν := μ) (fun g => ‖x g‖) (fun g => ‖y g‖)

omit [NormedSpace ℝ B] [CompleteSpace B] [StarModule 𝕜 B] [β.StronglyContinuous]
    [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarRight_congr {x x' : G → E.hilbert.V} {b b' : G → B}
    (hx : x =ᵐ[μ] x') (hb : b =ᵐ[μ] b') : E.haarRight μ x b =ᵐ[μ] E.haarRight μ x' b' := by
  have hprod : E.haarRightProductKernel x b =ᵐ[μ.prod μ] E.haarRightProductKernel x' b' := by
    filter_upwards [quasiMeasurePreserving_fst.ae hx, quasiMeasurePreserving_snd.ae hb] with z hz hw
    exact congrArg₂ (fun v a => E.hilbert.right (β z.1 a) v) hz hw
  have hkern : E.haarRightKernel x b =ᵐ[μ.prod μ] E.haarRightKernel x' b' :=
    (measurePreserving_prod_inv_mul μ μ).quasiMeasurePreserving.ae hprod
  have hswap : ∀ᵐ z : G × G ∂μ.prod μ, E.haarRightKernel x b z.swap = E.haarRightKernel x' b' z.swap :=
    measurePreserving_swap.quasiMeasurePreserving.ae hkern
  filter_upwards [ae_ae_of_ae_prod hswap] with g hg
  exact integral_congr_ae hg

omit [CompleteSpace B] [StarModule 𝕜 B] [β.StronglyContinuous] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarPairing_congr {x x' y y' : G → E.hilbert.V}
    (hx : x =ᵐ[μ] x') (hy : y =ᵐ[μ] y') : E.haarPairing μ x y =ᵐ[μ] E.haarPairing μ x' y' := by
  have hprod : E.haarPairingProductKernel x y =ᵐ[μ.prod μ] E.haarPairingProductKernel x' y' := by
    filter_upwards [quasiMeasurePreserving_fst.ae hx, quasiMeasurePreserving_snd.ae hy] with z hz hw
    exact congrArg₂ (fun v w => β z.1⁻¹ (E.hilbert.inner v w)) hz hw
  have hkern : E.haarPairingKernel x y =ᵐ[μ.prod μ] E.haarPairingKernel x' y' :=
    (measurePreserving_prod_mul μ μ).quasiMeasurePreserving.ae hprod
  have hswap : ∀ᵐ z : G × G ∂μ.prod μ, E.haarPairingKernel x y z.swap = E.haarPairingKernel x' y' z.swap :=
    measurePreserving_swap.quasiMeasurePreserving.ae hkern
  filter_upwards [ae_ae_of_ae_prod hswap] with g hg
  exact integral_congr_ae hg

section L1

variable [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]

def haarL1Right (x : Lp E.hilbert.V 1 μ) (b : LocallyCompact.HaarCrossedProduct β μ) : Lp E.hilbert.V 1 μ :=
  (memLp_one_iff_integrable.mpr (E.integrable_haarRight μ (L1.integrable_coeFn x) b.integrable)).toLp
    (E.haarRight μ x b)

omit [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
omit [NormedSpace ℝ B] [CompleteSpace B] [StarModule 𝕜 B] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarL1Right_ae (x : Lp E.hilbert.V 1 μ) (b : LocallyCompact.HaarCrossedProduct β μ) :
    (E.haarL1Right μ x b : G → E.hilbert.V) =ᵐ[μ] E.haarRight μ x b :=
  MemLp.coeFn_toLp _

omit [StarModule 𝕜 B] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
omit [IsScalarTower ℝ 𝕜 B] in
theorem norm_haarL1Right_le (x : Lp E.hilbert.V 1 μ) (b : LocallyCompact.HaarCrossedProduct β μ) :
    ‖E.haarL1Right μ x b‖ ≤ ‖x‖ * ‖b‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm x, b.norm_eq,
    integral_congr_ae ((E.haarL1Right_ae μ x b).mono fun _ h => congrArg norm h)]
  exact E.norm_haarRight_le μ (L1.integrable_coeFn x) b.integrable

def haarL1Pairing (x y : Lp E.hilbert.V 1 μ) : LocallyCompact.HaarCrossedProduct β μ :=
  LocallyCompact.HaarCrossedProduct.ofIntegrable (E.haarPairing μ x y)
    (E.integrable_haarPairing μ (L1.integrable_coeFn x) (L1.integrable_coeFn y))

omit [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
omit [CompleteSpace B] [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarL1Pairing_ae (x y : Lp E.hilbert.V 1 μ) :
    E.haarL1Pairing μ x y =ᵐ[μ] E.haarPairing μ x y :=
  LocallyCompact.HaarCrossedProduct.coe_ofIntegrable _ _

omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
omit [IsScalarTower ℝ 𝕜 B] in
theorem norm_haarL1Pairing_le (x y : Lp E.hilbert.V 1 μ) :
    ‖E.haarL1Pairing μ x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [(E.haarL1Pairing μ x y).norm_eq, L1.norm_eq_integral_norm x, L1.norm_eq_integral_norm y,
    integral_congr_ae ((E.haarL1Pairing_ae μ x y).mono fun _ h => congrArg norm h)]
  exact E.norm_haarPairing_le μ (L1.integrable_coeFn x) (L1.integrable_coeFn y)

end L1
end Bost.Analytic.EquivariantHilbertModule
