module

public import Bost.LocallyCompact.HaarWeightedAlgebra
public import Bost.LocallyCompact.WeightedBanachPair

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic

namespace Bost.LocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

def haarWeightRatio (L : ContinuousLength G) (g k : G) : ℝ :=
  L.weight (g * k) / (L.weight g * L.weight k)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem haarWeightRatio_nonneg (L : ContinuousLength G) (g k : G) : 0 ≤ haarWeightRatio L g k :=
  div_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem haarWeightRatio_le_one (L : ContinuousLength G) (g k : G) : haarWeightRatio L g k ≤ 1 :=
  (div_le_one (mul_pos (Real.exp_pos _) (Real.exp_pos _))).mpr (L.weight_mul_le g k)

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_haarWeightRatio (L : ContinuousLength G) : Continuous fun z : G × G => haarWeightRatio L z.1 z.2 := by
  have h := Real.continuous_exp.comp L.continuous_toFun
  exact (h.comp continuous_mul).div ((h.comp continuous_fst).mul (h.comp continuous_snd))
    fun z => (mul_pos (Real.exp_pos (L z.1)) (Real.exp_pos (L z.2))).ne'

section Kernel

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z]

def haarWeightedPairKernel (L : ContinuousLength G) (Φ : (G × G) × (V × W) → Z)
    (x : G → V) (y : G → W) (z : G × G) : Z :=
  haarWeightRatio L z.1 (z.1⁻¹ * z.2) • Φ ((z.1, z.1⁻¹ * z.2), (x z.1, y (z.1⁻¹ * z.2)))

def haarWeightedBilinear (L : ContinuousLength G) (Φ : (G × G) × (V × W) → Z)
    (x : G → V) (y : G → W) (h : G) : Z :=
  ∫ g, haarWeightedPairKernel L Φ x y (g, h) ∂μ

omit [NormedAddCommGroup V] [NormedAddCommGroup W] [CompleteSpace Z] in
theorem haarWeightedBilinear_congr (L : ContinuousLength G) (Φ : (G × G) × (V × W) → Z)
    {x x' : G → V} {y y' : G → W} (hx : x =ᵐ[μ] x') (hy : y =ᵐ[μ] y') :
    haarWeightedBilinear μ L Φ x y =ᵐ[μ] haarWeightedBilinear μ L Φ x' y' := by
  have hprod : ∀ᵐ z : G × G ∂μ.prod μ, Φ (z, (x z.1, y z.2)) = Φ (z, (x' z.1, y' z.2)) := by
    filter_upwards [quasiMeasurePreserving_fst.ae hx, quasiMeasurePreserving_snd.ae hy] with z hz hw
    rw [hz, hw]
  have hsh := (measurePreserving_prod_inv_mul μ μ).quasiMeasurePreserving.ae hprod
  have hk : haarWeightedPairKernel L Φ x y =ᵐ[μ.prod μ] haarWeightedPairKernel L Φ x' y' :=
    hsh.mono fun z hz => congrArg (haarWeightRatio L z.1 (z.1⁻¹ * z.2) • ·) hz
  have hs : ∀ᵐ z : G × G ∂μ.prod μ, haarWeightedPairKernel L Φ x y z.swap =
      haarWeightedPairKernel L Φ x' y' z.swap := measurePreserving_swap.quasiMeasurePreserving.ae hk
  filter_upwards [ae_ae_of_ae_prod hs] with h hh
  exact integral_congr_ae hh

omit [CompleteSpace Z] in
theorem haarWeightedBilinear_integrable_bound (L : ContinuousLength G)
    (Φ : (G × G) × (V × W) → Z) (hΦ : Continuous Φ) {C : ℝ} (_hC : 0 ≤ C)
    (hBound : ∀ g k x y, ‖Φ ((g, k), (x, y))‖ ≤ C * (‖x‖ * ‖y‖))
    {x : G → V} {y : G → W} (hx : Integrable x μ) (hy : Integrable y μ) :
    Integrable (haarWeightedPairKernel L Φ x y) (μ.prod μ) ∧
    Integrable (haarWeightedBilinear μ L Φ x y) μ ∧
      (∫ h, ‖haarWeightedBilinear μ L Φ x y h‖ ∂μ) ≤
        C * ((∫ g, ‖x g‖ ∂μ) * (∫ k, ‖y k‖ ∂μ)) := by
  let F (z : G × G) := haarWeightRatio L z.1 z.2 • Φ (z, (x z.1, y z.2))
  have hxy₁ := hx.1.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_fst
  have hxy₂ := hy.1.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_snd
  have hM := (hx.norm.mul_prod hy.norm).const_mul C
  have hFbound (z : G × G) : ‖F z‖ ≤ C * (‖x z.1‖ * ‖y z.2‖) := by
    change ‖haarWeightRatio L z.1 z.2 • Φ (z, (x z.1, y z.2))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (haarWeightRatio_nonneg L z.1 z.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (haarWeightRatio_le_one L z.1 z.2)).trans (hBound _ _ _ _)
  have hF : Integrable F (μ.prod μ) := hM.mono'
    ((continuous_haarWeightRatio L).aestronglyMeasurable.smul
      (hΦ.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk (hxy₁.prodMk hxy₂))))
    (ae_of_all _ hFbound)
  let K (z : G × G) := F (z.1, z.1⁻¹ * z.2)
  have hK : Integrable K (μ.prod μ) :=
    (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable hF
  have hi : Integrable (haarWeightedBilinear μ L Φ x y) μ := hK.integral_prod_right
  refine ⟨hK, hi, ?_⟩
  calc
    _ ≤ ∫ h, ∫ g, ‖K (g, h)‖ ∂μ ∂μ := integral_mono hi.norm hK.norm.integral_prod_right
      (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ z, ‖K z‖ ∂μ.prod μ := (integral_prod_symm _ hK.norm).symm
    _ = ∫ z, ‖F z‖ ∂μ.prod μ := (measurePreserving_prod_inv_mul μ μ).integral_comp
      (MeasurableEquiv.shearMulRight G).symm.measurableEmbedding (fun z => ‖F z‖)
    _ ≤ ∫ z : G × G, C * (‖x z.1‖ * ‖y z.2‖) ∂μ.prod μ := integral_mono hF.norm hM hFbound
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (C * ·) (integral_prod_mul (μ := μ) (ν := μ) (fun g => ‖x g‖) (fun k => ‖y k‖))

end Kernel

section Pair

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    {β : IsometricAction 𝕜 G B} [β.StronglyContinuous] (E : BanachPair 𝕜 B)

def haarPairLeftProduct (β : IsometricAction 𝕜 G B) (z : (G × G) × (B × E.Left)) : E.Left :=
  E.left (β (z.1.1 * z.1.2)⁻¹ z.2.1) z.2.2

def haarPairRightProduct (β : IsometricAction 𝕜 G B) (z : (G × G) × (E.Right × B)) : E.Right :=
  E.right (β z.1.1 z.2.2) z.2.1

def haarPairProduct (β : IsometricAction 𝕜 G B) (z : (G × G) × (E.Left × E.Right)) : B :=
  β z.1.1 (E.pairing z.2.1 z.2.2)

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_haarPairLeftProduct : Continuous (haarPairLeftProduct E β) := by
  have h₁ : Continuous (fun z : (G × G) × (B × E.Left) => β (z.1.1 * z.1.2)⁻¹ z.2.1) :=
    β.continuous_uncurry.comp
      ((((continuous_fst.fst : Continuous fun z : (G × G) × (B × E.Left) => z.1.1).mul
        continuous_fst.snd).inv).prodMk continuous_snd.fst)
  exact (E.left.continuous.comp h₁).clm_apply continuous_snd.snd

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_haarPairRightProduct : Continuous (haarPairRightProduct E β) := by
  have h₁ : Continuous (fun z : (G × G) × (E.Right × B) => β z.1.1 z.2.2) :=
    β.continuous_uncurry.comp (continuous_fst.fst.prodMk continuous_snd.snd)
  exact (E.right.continuous.comp h₁).clm_apply continuous_snd.fst

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_haarPairProduct : Continuous (haarPairProduct E β) :=
  β.continuous_uncurry.comp (continuous_fst.fst.prodMk
    ((E.pairing.continuous.comp continuous_snd.fst).clm_apply continuous_snd.snd))

theorem haarPairLeft_integrable_bound [NormedSpace ℝ E.Left] (L : ContinuousLength G)
    {b : G → B} {x : G → E.Left} (hb : Integrable b μ) (hx : Integrable x μ) :
    Integrable (haarWeightedBilinear μ L (haarPairLeftProduct E β) b x) μ ∧
      (∫ h, ‖haarWeightedBilinear μ L (haarPairLeftProduct E β) b x h‖ ∂μ) ≤
        ‖E.left‖ * ((∫ g, ‖b g‖ ∂μ) * (∫ g, ‖x g‖ ∂μ)) := by
  exact (haarWeightedBilinear_integrable_bound μ L _ (continuous_haarPairLeftProduct E) (norm_nonneg _)
    (fun g k a v => by
      calc
        ‖E.left (β (g * k)⁻¹ a) v‖ ≤ ‖E.left (β (g * k)⁻¹ a)‖ * ‖v‖ := le_opNorm _ _
        _ ≤ (‖E.left‖ * ‖β (g * k)⁻¹ a‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
        _ = _ := by rw [β.norm_apply, mul_assoc]) hb hx).2

theorem haarPairRight_integrable_bound [NormedSpace ℝ E.Right] (L : ContinuousLength G)
    {x : G → E.Right} {b : G → B} (hx : Integrable x μ) (hb : Integrable b μ) :
    Integrable (haarWeightedBilinear μ L (haarPairRightProduct E β) x b) μ ∧
      (∫ h, ‖haarWeightedBilinear μ L (haarPairRightProduct E β) x b h‖ ∂μ) ≤
        ‖E.right‖ * ((∫ g, ‖x g‖ ∂μ) * (∫ g, ‖b g‖ ∂μ)) := by
  exact (haarWeightedBilinear_integrable_bound μ L _ (continuous_haarPairRightProduct E) (norm_nonneg _)
    (fun g k v a => by
      calc
        ‖E.right (β g a) v‖ ≤ ‖E.right (β g a)‖ * ‖v‖ := le_opNorm _ _
        _ ≤ (‖E.right‖ * ‖β g a‖) * ‖v‖ := mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
        _ = _ := by rw [β.norm_apply, mul_assoc, mul_comm ‖a‖]) hx hb).2

theorem haarPair_integrable_bound [NormedSpace ℝ B] [CompleteSpace B] (L : ContinuousLength G)
    {x : G → E.Left} {y : G → E.Right} (hx : Integrable x μ) (hy : Integrable y μ) :
    Integrable (haarWeightedBilinear μ L (haarPairProduct E β) x y) μ ∧
      (∫ h, ‖haarWeightedBilinear μ L (haarPairProduct E β) x y h‖ ∂μ) ≤
        (∫ g, ‖x g‖ ∂μ) * (∫ g, ‖y g‖ ∂μ) := by
  obtain ⟨_, hi, h⟩ := haarWeightedBilinear_integrable_bound μ L _ (continuous_haarPairProduct E) zero_le_one
    (fun g _ a v => by
      change ‖β g (E.pairing a v)‖ ≤ 1 * (‖a‖ * ‖v‖)
      rw [β.norm_apply, one_mul]
      exact E.pairing_bound a v) hx hy
  exact ⟨hi, by rwa [one_mul] at h⟩

end Pair

end Bost.LocallyCompact
