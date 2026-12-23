module

public import Bost.LocallyCompact.HaarApproximateIdentity
public import Bost.LocallyCompact.HaarWeightedAlgebra

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Bost.Analytic
open scoped Pointwise

namespace Bost.LocallyCompact

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [CompleteSpace A] (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  (μ : Measure G) [IsHaarMeasure μ] [SFinite μ] (L : ContinuousLength G)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [SFinite μ] in
theorem integrable_weighted_of_compact {f : G → A} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (weightedRepresentative L f) μ := by
  have hw : Continuous (fun g => L.weight g) := Real.continuous_exp.comp L.continuous_toFun
  apply (hw.smul hf).integrable_of_hasCompactSupport
  exact HasCompactSupport.intro' hs isClosed_closure (fun g hg => by
    change L.weight g • f g = 0
    rw [image_eq_zero_of_notMem_tsupport hg, smul_zero])

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem exists_weightedHaarLeftApproximation {f : G → A} (hf : Continuous f) (hs : HasCompactSupport f)
    (e : A) (he : ‖e‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let a := WeightedHaarCrossedProduct.ofIntegrable (α := α) f (integrable_weighted_of_compact μ L hf hs)
    let c := WeightedHaarCrossedProduct.ofIntegrable (α := α) (fun g => e * f g)
      (integrable_weighted_of_compact μ L (continuous_const.mul hf)
        (HasCompactSupport.intro' hs isClosed_closure (fun g hg => by
          rw [image_eq_zero_of_notMem_tsupport hg, mul_zero])))
    ∃ b : WeightedHaarCrossedProduct α μ L, ‖b‖ ≤ 1 ∧ ‖b * a - c‖ ≤ ε := by
  intro a c
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : G)
  let F (z : G × G) := L.weight z.2 • ((L.weight z.1)⁻¹ • (e * α z.1 (f (z.1⁻¹ * z.2))))
  have hw : Continuous (fun g => L.weight g) := Real.continuous_exp.comp L.continuous_toFun
  have hwi : Continuous fun g => (L.weight g)⁻¹ := hw.inv₀ fun g => (Real.exp_pos (L g)).ne'
  have hF : Continuous F := (hw.comp continuous_snd).smul ((hwi.comp continuous_fst).smul
    (continuous_const.mul (α.continuous_uncurry.comp
      (continuous_fst.prodMk (hf.comp (continuous_fst.inv.mul continuous_snd))))))
  have hS : ∀ t ∈ K, ∀ g ∉ K * tsupport f, F (t, g) = 0 := by
    intro t ht g hg
    have hf0 : f (t⁻¹ * g) = 0 := image_eq_zero_of_notMem_tsupport fun hh =>
      hg ⟨t, ht, t⁻¹ * g, hh, mul_inv_cancel_left t g⟩
    simp only [F, hf0, map_zero, mul_zero, smul_zero]
  obtain ⟨p, hp, _, hp₀, hp₁, hclose⟩ :=
    exists_haarAverage_close μ F hF hK hKn (hK.mul hs) hS hε
  let k (t : G) := (p t * (L.weight t)⁻¹) • e
  have hk (t : G) : weightedRepresentative L k t = p t • e := by
    have hwpos : 0 < L.weight t := Real.exp_pos _
    rw [show weightedRepresentative L k t = L.weight t • ((p t * (L.weight t)⁻¹) • e) from rfl, smul_smul,
      mul_left_comm, mul_inv_cancel₀ hwpos.ne', mul_one]
  have hpI : Integrable p μ := p.continuous.integrable_of_hasCompactSupport hp
  have hkI : Integrable (weightedRepresentative L k) μ := (hpI.smul_const e).congr (ae_of_all _ fun t => (hk t).symm)
  let b : WeightedHaarCrossedProduct α μ L := WeightedHaarCrossedProduct.ofIntegrable k hkI
  have hb := WeightedHaarCrossedProduct.coe_ofIntegrable (α := α) k hkI
  have hbn : ‖b‖ ≤ 1 := by
    rw [WeightedHaarCrossedProduct.norm_eq]
    have hn : (∫ t, ‖b t‖ ∂μ) = ∫ t, p t * ‖e‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hb] with t ht
      rw [ht, hk, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp₀ t)]
    rw [hn, integral_mul_const, hp₁, one_mul]
    exact he
  refine ⟨b, hbn, ?_⟩
  have ha := WeightedHaarCrossedProduct.coe_ofIntegrable (α := α) f (integrable_weighted_of_compact μ L hf hs)
  have hbu : WeightedHaarCrossedProduct.unweight L b =ᵐ[μ] k := by
    filter_upwards [hb] with t ht
    rw [show WeightedHaarCrossedProduct.unweight L b t = (L.weight t)⁻¹ • b t from rfl, ht]
    exact congrFun (WeightedHaarCrossedProduct.unweight_weightedRepresentative (L := L) k) t
  have hau : WeightedHaarCrossedProduct.unweight L a =ᵐ[μ] f := by
    filter_upwards [ha] with t ht
    rw [show WeightedHaarCrossedProduct.unweight L a t = (L.weight t)⁻¹ • a t from rfl, ht]
    exact congrFun (WeightedHaarCrossedProduct.unweight_weightedRepresentative (L := L) f) t
  have hab := (WeightedHaarCrossedProduct.weightedMul_coe b a).trans
    ((twistedConvolution_congr α μ hbu hau).mono fun t ht => congrArg (L.weight t • ·) ht)
  have hcs : HasCompactSupport (fun g => e * f g) := HasCompactSupport.intro' hs isClosed_closure
    (fun g hg => by rw [image_eq_zero_of_notMem_tsupport hg, mul_zero])
  have hc := WeightedHaarCrossedProduct.coe_ofIntegrable (α := α) (fun g => e * f g)
    (integrable_weighted_of_compact μ L (continuous_const.mul hf) hcs)
  have hconv (h : G) : weightedRepresentative L (twistedConvolution α μ k f) h = ∫ t, p t • F (t, h) ∂μ := by
    change L.weight h • (∫ t, k t * α t (f (t⁻¹ * h)) ∂μ) = _
    rw [← integral_smul]
    apply integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [k, F]
    simp only [smul_mul_assoc, smul_smul, mul_left_comm]
  have heval (h : G) : F (1, h) = weightedRepresentative L (fun g => e * f g) h := by
    have h1 : L.weight 1 = 1 := by change Real.exp (L 1) = 1; rw [L.one, Real.exp_zero]
    simp only [F, h1, inv_one, one_smul, one_mul, α.one_apply, weightedRepresentative]
  rw [WeightedHaarCrossedProduct.norm_eq]
  calc
    _ = ∫ h, ‖(∫ t, p t • F (t, h) ∂μ) - F (1,h)‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (show Lp A 1 μ from b * a) (show Lp A 1 μ from c), hab, hc]
        with h hsub hpot hc₀
      change (b * a - c : WeightedHaarCrossedProduct α μ L) h = (b * a) h - c h at hsub
      rw [hsub, hpot, hc₀]
      change ‖weightedRepresentative L (twistedConvolution α μ k f) h -
        weightedRepresentative L (fun g => e * f g) h‖ = _
      rw [hconv, heval]
    _ ≤ ε := hclose

end Bost.LocallyCompact
