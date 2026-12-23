module

public import Bost.LocallyCompact.HaarConvolution

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory MeasureTheory.Measure Function Set

namespace Bost.LocallyCompact

variable {U G R : Type*} [MeasurableSpace U] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]

variable (ξ : Measure U) [SFinite ξ] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
variable (b : U → G) (hb : Measurable b)

def endpointShear : U × G ≃ᵐ U × G where
  toEquiv :=
    { toFun := fun z => (z.1,b z.1 * z.2)
      invFun := fun z => (z.1,(b z.1)⁻¹ * z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  measurable_toFun := measurable_fst.prodMk ((hb.comp measurable_fst).mul measurable_snd)
  measurable_invFun := measurable_fst.prodMk ((hb.comp measurable_fst).inv.mul measurable_snd)

theorem measurePreserving_endpointShear :
    MeasurePreserving (endpointShear b hb) (ξ.prod μ) (ξ.prod μ) :=
  (MeasurePreserving.id ξ).skew_product ((hb.comp measurable_fst).mul measurable_snd)
    (ae_of_all _ fun x => (measurePreserving_mul_left μ (b x)).map_eq)

def endpointDensity (k : U × G → R) (h : G) : R := ∫ x, k (x,(b x)⁻¹*h) ∂ξ

omit [CompleteSpace R] in
include hb in
theorem integrable_endpointDensity {k : U × G → R} (hk : Integrable k (ξ.prod μ)) :
    Integrable (endpointDensity ξ b k) μ :=
  ((measurePreserving_endpointShear ξ μ b hb).symm (endpointShear b hb)).integrable_comp_of_integrable
    hk |>.integral_prod_right

omit [CompleteSpace R] in
include hb in
theorem norm_endpointDensity_le {k : U × G → R} (hk : Integrable k (ξ.prod μ)) :
    (∫ h, ‖endpointDensity ξ b k h‖ ∂μ) ≤ ∫ z, ‖k z‖ ∂(ξ.prod μ) := by
  let s := endpointShear b hb
  have hs := (measurePreserving_endpointShear ξ μ b hb).symm s
  have H := (hs.integrable_comp_of_integrable hk).norm
  calc
    (∫ h, ‖endpointDensity ξ b k h‖ ∂μ) ≤ ∫ h, ∫ a, ‖(k ∘ s.symm) (a,h)‖ ∂ξ ∂μ :=
      integral_mono (integrable_endpointDensity ξ μ b hb hk).norm H.integral_prod_right
        (fun h => norm_integral_le_integral_norm _)
    _ = ∫ z, ‖(k ∘ s.symm) z‖ ∂(ξ.prod μ) := (integral_prod_symm _ H).symm
    _ = _ := hs.integral_comp s.symm.measurableEmbedding (fun z => ‖k z‖)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace R] [SFinite ξ] in
theorem indicator_endpointDensity (k : U × G → R) (V : Set G) :
    V.indicator (endpointDensity ξ b k) =
      endpointDensity ξ b (indicator ((fun z : U × G => b z.1 * z.2) ⁻¹' V) k) := by
  funext h
  by_cases hh : h ∈ V
  · rw [indicator_of_mem hh]
    unfold endpointDensity
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hm : (x,(b x)⁻¹ * h) ∈ (fun z : U × G => b z.1 * z.2) ⁻¹' V := by
      change b x * ((b x)⁻¹ * h) ∈ V
      simpa
    exact (indicator_of_mem hm k).symm
  · rw [indicator_of_notMem hh]
    have he : (fun x => indicator ((fun z : U × G => b z.1 * z.2) ⁻¹' V) k (x, (b x)⁻¹*h)) =
        fun _ => (0 : R) := by
      funext x
      have hm : (x,(b x)⁻¹ * h) ∉ (fun z : U × G => b z.1 * z.2) ⁻¹' V := by
        change b x * ((b x)⁻¹ * h) ∉ V
        simpa
      exact indicator_of_notMem hm k
    unfold endpointDensity
    rw [he, integral_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace R] [SFinite ξ] in
theorem smul_endpointDensity (k : U × G → R) (c : G → ℝ) (h : G) :
    endpointDensity ξ b (fun z => c (b z.1 * z.2) • k z) h = c h • endpointDensity ξ b k h := by
  simp [endpointDensity, integral_smul]

omit [CompleteSpace R] in
include hb in
theorem setIntegral_endpointDensity {k : U × G → R} (hk : Integrable k (ξ.prod μ))
    (V : Set G) (hV : MeasurableSet V) :
    (∫ h in V, endpointDensity ξ b k h ∂μ) =
      ∫ z, indicator ((fun z : U × G => b z.1 * z.2) ⁻¹' V) k z ∂(ξ.prod μ) := by
  let k' := indicator ((fun z : U × G => b z.1 * z.2) ⁻¹' V) k
  have hk' : Integrable k' (ξ.prod μ) := hk.indicator (((hb.comp measurable_fst).mul measurable_snd) hV)
  have hs := (measurePreserving_endpointShear ξ μ b hb).symm (endpointShear b hb)
  rw [← integral_indicator hV, indicator_endpointDensity]
  change (∫ h, ∫ x, (k' ∘ (endpointShear b hb).symm) (x,h) ∂ξ ∂μ) = _
  rw [← integral_prod_symm _ (hs.integrable_comp_of_integrable hk')]
  exact hs.integral_comp (endpointShear b hb).symm.measurableEmbedding _

section Convolution

variable {𝕜 A : Type*} [NormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [NormedSpace ℝ A] [CompleteSpace A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [μ.IsMulLeftInvariant] [SFinite μ] [CompleteSpace A] [α.StronglyContinuous] in
theorem endpointDensity_twoLetters (f k : G → A) :
    endpointDensity μ (id : G → G) (productKernel α f k) = twistedConvolution α μ f k := rfl

omit [CompleteSpace A] in
theorem setIntegral_twistedConvolution_endpoint {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ)
    {V : Set G} (hV : MeasurableSet V) :
    (∫ h in V, twistedConvolution α μ f k h ∂μ) =
      ∫ z, indicator ((fun z : G × G => z.1 * z.2) ⁻¹' V) (productKernel α f k) z ∂(μ.prod μ) := by
  rw [← endpointDensity_twoLetters μ α f k]
  exact setIntegral_endpointDensity μ μ id measurable_id (integrable_productKernel α μ hf hk) V hV

omit [CompleteSpace A] in
theorem setIntegral_merge_idempotent {p : G → A} (hp : Integrable p μ)
    (hidem : twistedConvolution α μ p p =ᵐ[μ] p) {V : Set G} (hV : MeasurableSet V) :
    (∫ z, indicator ((fun z : G × G => z.1 * z.2) ⁻¹' V) (productKernel α p p) z ∂(μ.prod μ)) =
      ∫ h in V, p h ∂μ := by
  rw [← setIntegral_twistedConvolution_endpoint μ α hp hp hV]
  exact integral_congr_ae (ae_restrict_of_ae hidem)

end Convolution

end Bost.LocallyCompact
