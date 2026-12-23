module

public import Bost.Criterion.Gamma.CornerLambda
public import Bost.Criterion.Gamma.CornerCentralColumn
public import Bost.Criterion.Gamma.CutoffIsometry

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Pointwise ZeroAtInfty

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.TopSide

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

variable {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y]
  [ProperSMul G Y] (θ : CentralAction D Y) (c : Cutoff μ Y)
  (b : G → D.alg.carrier) (hb : Continuous b) (hbc : HasCompactSupport b)

def kernelValue (g s : G) : D.alg.carrier :=
  (θ.hom (cutoffRoot c)).fst (D.alg.action s⁻¹ (b (s * g)))

include hb in
omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [ContinuousSMul G Y] [ProperSMul G Y] in
theorem continuous_kernelValue :
    Continuous fun z : G × G => kernelValue μ D θ c b z.1 z.2 :=
  (θ.hom (cutoffRoot c)).fst.continuous.comp
    ((IsometricAction.continuous_uncurry D.alg.action).comp
      (continuous_snd.inv.prodMk (hb.comp (continuous_snd.mul continuous_fst))))

include hbc in
omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [ContinuousSMul G Y] [ProperSMul G Y] in
theorem compactSupport_kernelValue (g : G) :
    HasCompactSupport fun s => kernelValue μ D θ c b g s := by
  refine HasCompactSupport.intro (hbc.isCompact.mul (isCompact_singleton (x := g⁻¹)))
    fun s hs => ?_
  have h : s * g ∉ tsupport b := fun h => hs (by
    have h' : (s * g) * g⁻¹ ∈ tsupport b * {g⁻¹} := mul_mem_mul h rfl
    rwa [mul_inv_cancel_right] at h')
  rw [kernelValue, image_eq_zero_of_notMem_tsupport h, map_zero, map_zero]

def kernelVector (g : G) : Lp D.alg.carrier 2 μ :=
  Regular.lpOf μ D (fun s => kernelValue μ D θ c b g s)
    ((continuous_kernelValue μ D θ c b hb).comp (continuous_const.prodMk continuous_id))
    (compactSupport_kernelValue μ D θ c b hbc g)

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] [SFinite μ]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [ContinuousSMul G Y] [ProperSMul G Y] in
theorem kernelVector_ae (g : G) :
    (kernelVector μ D θ c b hb hbc g : G → D.alg.carrier) =ᵐ[μ]
      fun s => kernelValue μ D θ c b g s :=
  Regular.lpOf_ae μ D _ _ _

omit [SecondCountableTopology G] [InnerRegular μ] [SFinite μ] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [ContinuousSMul G Y] [ProperSMul G Y] in
theorem continuous_kernelVector : Continuous fun g => kernelVector μ D θ c b hb hbc g := by
  refine continuous_lp_family μ D (fun g s => kernelValue μ D θ c b g s)
    (continuous_kernelValue μ D θ c b hb) _ (kernelVector_ae μ D θ c b hb hbc) fun g₀ => ?_
  obtain ⟨N, hN, hn⟩ := exists_compact_mem_nhds g₀
  refine ⟨N, hn, tsupport b * N⁻¹, hbc.isCompact.mul hN.inv, fun g hg s hs => ?_⟩
  have h : s * g ∉ tsupport b := fun h => hs (by
    have h' : (s * g) * g⁻¹ ∈ tsupport b * N⁻¹ := mul_mem_mul h (inv_mem_inv.mpr hg)
    rwa [mul_inv_cancel_right] at h')
  rw [kernelValue, image_eq_zero_of_notMem_tsupport h, map_zero, map_zero]

include hbc in
omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] [SFinite μ]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [ContinuousSMul G Y] [ProperSMul G Y] in
theorem compactSupport_kernelVector (C : Set G) (hC : IsCompact C)
    (h : ∀ s ∉ C, ∀ g, (θ.hom (cutoffRoot c)).fst (D.alg.action s⁻¹ (b g)) = 0) :
    HasCompactSupport fun g => kernelVector μ D θ c b hb hbc g := by
  refine HasCompactSupport.intro (hC.inv.mul hbc.isCompact) fun g hg => Lp.ext ?_
  filter_upwards [kernelVector_ae μ D θ c b hb hbc g, Lp.coeFn_zero D.alg.carrier 2 μ] with s h₁ h₂
  rw [h₁, h₂, Pi.zero_apply]
  by_cases hs : s ∈ C
  swap
  · exact h s hs (s * g)
  have h' : s * g ∉ tsupport b := fun h' => hg (by
    have h'' : s⁻¹ * (s * g) ∈ C⁻¹ * tsupport b := mul_mem_mul (inv_mem_inv.mpr hs) h'
    rwa [inv_mul_cancel_left] at h'')
  rw [kernelValue, image_eq_zero_of_notMem_tsupport h', map_zero, map_zero]

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [ProperSMul G Y] in
theorem translate_kernelVector (x g : G) :
    Regular.translateValue μ D x⁻¹ (kernelVector μ D θ c b hb hbc g) =
      (modularWeight x : ℂ) • Regular.multiply μ D (θ.hom (cutoffRootAt c x))
        (orbitVector μ D b hb hbc x g) := by
  have hs : Regular.modularScale x⁻¹ = modularWeight x := by
    have h₁ := Regular.modularScale_sq x⁻¹
    rw [map_inv, NNReal.coe_inv, mul_inv_eq_one₀ (Regular.modularCharacter_real_pos x).ne'] at h₁
    refine (sq_eq_sq₀ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (modularFunction_pos x).le _)).mp ?_
    rw [sq, sq]
    exact h₁.trans (modularWeight_sq x).symm
  refine Lp.ext ?_
  filter_upwards [Regular.translateValue_ae μ D x⁻¹ (kernelVector μ D θ c b hb hbc g),
    (Regular.quasiMeasurePreserving_right μ x⁻¹).ae (kernelVector_ae μ D θ c b hb hbc g),
    Lp.coeFn_smul (modularWeight x : ℂ) (Regular.multiply μ D (θ.hom (cutoffRootAt c x))
      (orbitVector μ D b hb hbc x g)),
    Regular.multiply_ae μ D (θ.hom (cutoffRootAt c x)) (orbitVector μ D b hb hbc x g),
    orbitVector_ae μ D b hb hbc x g] with t h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, Pi.smul_apply, h₄, h₅, hs]
  refine congrArg ((modularWeight x : ℂ) • ·) ?_
  refine (θ.equivariant x⁻¹ (cutoffRoot c) (cutoffRootAt c x) (fun _ => rfl) _).symm.trans
    (congrArg (θ.hom (cutoffRootAt c x)).fst ?_)
  refine (DFunLike.congr_fun (map_mul D.alg.action.toMonoidHom x⁻¹ (t * x⁻¹)⁻¹) _).symm.trans ?_
  rw [show x⁻¹ * (t * x⁻¹)⁻¹ = t⁻¹ by group]

end Bost.Criterion.Gamma
