module

public import Bost.Criterion.Gamma.Commute
public import Bost.Criterion.Gamma.Equivariant
public import Bost.Criterion.Gamma.Crossed
public import Bost.Criterion.Gamma.Action

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace Filter ContinuousLinearMap Set
open scoped ENNReal ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {D D' : Obj.{u} ℂ G} (f : EquivHom D D')

local instance descentMapSourceCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

local instance descentMapTargetCStar : NonUnitalCStarAlgebra (reducedCarrier μ D') :=
  universalReducedHaarCStarAlgebra D'.alg.action μ

local instance descentMapOrder (E : Obj.{u} ℂ G) : PartialOrder E.alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance descentMapStarOrder (E : Obj.{u} ℂ G) : StarOrderedRing E.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def coeffCLM : D.alg.carrier →L[ℂ] D'.alg.carrier :=
  LinearMap.mkContinuous
    { toFun := f.toHom
      map_add' := map_add f.toHom
      map_smul' := map_smul f.toHom } 1
    (fun a => (f.norm_le a).trans_eq (one_mul _).symm)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem coeffCLM_apply (a : D.alg.carrier) : coeffCLM f a = f.toHom a := rfl

def mapValue : Lp D.alg.carrier 2 μ →L[ℂ] Lp D'.alg.carrier 2 μ := (coeffCLM f).compLpL 2 μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem mapValue_ae (ζ : Lp D.alg.carrier 2 μ) :
    (mapValue μ f ζ : G → D'.alg.carrier) =ᵐ[μ] fun t => f.toHom (ζ t) :=
  (coeffCLM f).coeFn_compLpL ζ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem integral_star_mapValue (ζ η : Lp D.alg.carrier 2 μ) :
    (∫ t, star (mapValue μ f ζ t) * mapValue μ f η t ∂μ) =
      f.toHom (∫ t, star (ζ t) * η t ∂μ) := by
  rw [← coeffCLM_apply, ← (coeffCLM f).integral_comp_comm (pairing_integrable μ D ζ η)]
  refine integral_congr_ae ?_
  filter_upwards [mapValue_ae μ f ζ, mapValue_ae μ f η] with t h₁ h₂
  rw [h₁, h₂, coeffCLM_apply, map_mul, map_star]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem norm_columnIn_mapValue (ζ : Lp D.alg.carrier 2 μ) :
    ‖columnIn μ D' (mapValue μ f ζ)‖ ≤ ‖columnIn μ D ζ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_columnIn_sq, norm_columnIn_sq, integral_star_mapValue]
  exact f.norm_le _

def mapSpace : Space μ D →L[ℂ] Space μ D' :=
  ((columnIn μ D' : Lp D'.alg.carrier 2 μ →ₗ[ℂ] Space μ D') ∘ₗ
      (mapValue μ f : Lp D.alg.carrier 2 μ →ₗ[ℂ] Lp D'.alg.carrier 2 μ)).extendOfNorm
    (columnIn μ D : Lp D.alg.carrier 2 μ →ₗ[ℂ] Space μ D)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem mapSpace_columnIn (ζ : Lp D.alg.carrier 2 μ) :
    mapSpace μ f (columnIn μ D ζ) = columnIn μ D' (mapValue μ f ζ) :=
  LinearMap.extendOfNorm_eq (denseRange_columnIn μ D)
    ⟨1, fun η => (norm_columnIn_mapValue μ f η).trans_eq (one_mul _).symm⟩ ζ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem pair_mapSpace (x y : Space μ D) :
    pair μ D' (mapSpace μ f x) (mapSpace μ f y) = f.toHom (pair μ D x y) := by
  have hf : Continuous fun a : D.alg.carrier => f.toHom a := (coeffCLM f).continuous
  refine isClosed_property ((denseRange_columnIn μ D).prodMap (denseRange_columnIn μ D))
    (isClosed_eq ((continuous_pair μ D').comp
      (((mapSpace μ f).continuous.comp continuous_fst).prodMk
        ((mapSpace μ f).continuous.comp continuous_snd))) (hf.comp (continuous_pair μ D)))
    (fun z => ?_) (x,y)
  change pair μ D' (mapSpace μ f (columnIn μ D z.1)) (mapSpace μ f (columnIn μ D z.2)) =
    f.toHom (pair μ D (columnIn μ D z.1) (columnIn μ D z.2))
  rw [mapSpace_columnIn, mapSpace_columnIn, pair_columnIn, pair_columnIn, integral_star_mapValue]

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem actCLM_mapSpace (g : G) (x : Space μ D) :
    actCLM μ D' g (mapSpace μ f x) = mapSpace μ f (actCLM μ D g x) := by
  refine columnIn_ext μ D (f := fun y => actCLM μ D' g (mapSpace μ f y))
    (g := fun y => mapSpace μ f (actCLM μ D g y))
    ((actCLM μ D' g).continuous.comp (mapSpace μ f).continuous)
    ((mapSpace μ f).continuous.comp (actCLM μ D g).continuous) (fun ζ => ?_) x
  rw [mapSpace_columnIn, actCLM_columnIn, actCLM_columnIn, mapSpace_columnIn]
  refine congrArg (columnIn μ D') (Lp.ext ?_)
  filter_upwards [translateValue_ae μ D' g (mapValue μ f ζ), translateValue_ae μ D g ζ,
    mapValue_ae μ f (translateValue μ D g ζ),
    (quasiMeasurePreserving_right μ g).ae (mapValue_ae μ f ζ)] with t h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₂, h₄, map_smul, f.equivariant]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem multiplyOp_mapSpace (m : 𝓜(ℂ, D.alg.carrier)) (m' : 𝓜(ℂ, D'.alg.carrier))
    (hm : ∀ d, f.toHom (m.fst d) = m'.fst (f.toHom d)) (x : Space μ D) :
    multiplyOp μ D' m' (mapSpace μ f x) = mapSpace μ f (multiplyOp μ D m x) := by
  refine columnIn_ext μ D (f := fun y => multiplyOp μ D' m' (mapSpace μ f y))
    (g := fun y => mapSpace μ f (multiplyOp μ D m y))
    ((multiplyOp μ D' m').continuous.comp (mapSpace μ f).continuous)
    ((mapSpace μ f).continuous.comp (multiplyOp μ D m).continuous) (fun ζ => ?_) x
  rw [mapSpace_columnIn, multiplyOp_columnIn, multiplyOp_columnIn, mapSpace_columnIn]
  refine congrArg (columnIn μ D') (Lp.ext ?_)
  filter_upwards [multiply_ae μ D' m' (mapValue μ f ζ), mapValue_ae μ f ζ,
    mapValue_ae μ f (multiply μ D m ζ), multiply_ae μ D m ζ] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, hm]

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular]
    [SFinite μ] in
theorem mapValue_diagonal (a : D.alg.carrier) (ζ : Lp D.alg.carrier 2 μ)
    (t : G) :
    mapValue μ f (diagonal μ D a (shift μ D t ζ)) =
      diagonal μ D' (f.toHom a) (shift μ D' t (mapValue μ f ζ)) := by
  refine Lp.ext ?_
  filter_upwards [mapValue_ae μ f (diagonal μ D a (shift μ D t ζ)),
    diagonalValue_ae μ D a (shift μ D t ζ), shift_ae μ D t ζ,
    diagonalValue_ae μ D' (f.toHom a) (shift μ D' t (mapValue μ f ζ)),
    shift_ae μ D' t (mapValue μ f ζ),
    (measurePreserving_mul_left μ t⁻¹).quasiMeasurePreserving.ae (mapValue_ae μ f ζ)]
    with s h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, diagonal_apply, h₂, h₃, diagonal_apply, h₄, h₅, h₆, map_mul, f.equivariant]

theorem continuous_leftOp_vector (z : reducedCarrier μ D) :
    Continuous fun x : Space μ D => leftOp μ D z x :=
  (leftOp μ D z).continuous

theorem continuous_leftOp_operator (x : Space μ D) :
    Continuous fun z : reducedCarrier μ D => leftOp μ D z x := by
  let L : reducedCarrier μ D →ₗ[ℂ] Space μ D :=
    { toFun := fun z => leftOp μ D z x
      map_add' := fun a b => leftOp_add μ D a b x
      map_smul' := fun c a => leftOp_smul μ D c a x }
  refine AddMonoidHomClass.continuous_of_bound L ‖x‖ (fun z => ?_)
  change ‖z.val.comp (val μ D x)‖ ≤ ‖val μ D x‖ * ‖z.val‖
  rw [mul_comm]
  exact opNorm_comp_le _ _

theorem leftOp_mapSpace (z : reducedCarrier μ D) (x : Space μ D) :
    leftOp μ D' (universalReducedHaarMap μ f.toHom f.equivariant z) (mapSpace μ f x) =
      mapSpace μ f (leftOp μ D z x) := by
  refine isClosed_property (denseRange_universalRegularHaarComparison D.alg.action μ)
    (isClosed_eq ((continuous_leftOp_operator μ (mapSpace μ f x)).comp
      (continuous_universalReducedHaarMap μ f.toHom f.equivariant))
      ((mapSpace μ f).continuous.comp (continuous_leftOp_operator μ x))) (fun g => ?_) z
  refine columnIn_ext μ D
    (f := fun y => leftOp μ D' (universalReducedHaarMap μ f.toHom f.equivariant
      (universalRegularHaarComparison D.alg.action μ g)) (mapSpace μ f y))
    (g := fun y => mapSpace μ f (leftOp μ D (universalRegularHaarComparison D.alg.action μ g) y))
    ((continuous_leftOp_vector μ _).comp (mapSpace μ f).continuous)
    ((mapSpace μ f).continuous.comp (continuous_leftOp_vector μ _)) (fun ζ => ?_) x
  rw [universalReducedHaarMap_apply, mapSpace_columnIn, leftOp_comparison_columnIn,
    leftOp_comparison_columnIn,
    ← (mapSpace μ f).integral_comp_comm (integrable_columnIn_integrand μ D
      (show Lp D.alg.carrier 1 μ from g) ζ)]
  refine integral_congr_ae ?_
  have hm : ∀ᵐ t ∂μ, (show Lp D'.alg.carrier 1 μ from
      HaarCrossedProduct.mapCoefficients f.toHom.toNonUnitalAlgHom
        (continuous_nonUnitalCStarHom f.toHom) f.equivariant g) t =
      f.toHom ((show Lp D.alg.carrier 1 μ from g) t) :=
    ContinuousLinearMap.coeFn_compLpL _ _
  filter_upwards [hm] with t ht
  rw [mapSpace_columnIn, mapValue_diagonal]
  exact congrArg (fun a => columnIn μ D' (diagonal μ D' a (shift μ D' t (mapValue μ f ζ)))) ht

theorem continuous_leftOp_push (x : Space μ D') :
    Continuous fun z : reducedCarrier μ D =>
      leftOp μ D' (universalReducedHaarMap μ f.toHom f.equivariant z) x :=
  (continuous_leftOp_operator μ x).comp (continuous_universalReducedHaarMap μ f.toHom f.equivariant)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular]
    [SFinite μ] in
theorem integral_mem_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (N : Submodule ℂ E) (hN : IsClosed (N : Set E)) (φ : G → E) (h : ∀ᵐ t ∂μ, φ t ∈ N) :
    (∫ t, φ t ∂μ) ∈ N := by
  have : IsClosed (N : Set E) := hN
  by_cases hφ : Integrable φ μ
  · refine (Submodule.Quotient.mk_eq_zero N).mp ?_
    have h₁ := N.mkQL.integral_comp_comm hφ
    refine h₁.symm.trans (integral_eq_zero_of_ae ?_)
    filter_upwards [h] with t ht
    exact (Submodule.Quotient.mk_eq_zero N).mpr ht
  · rw [integral_undef hφ]
    exact N.zero_mem

theorem leftOp_push_mem (N : Submodule ℂ (Space μ D')) (hN : IsClosed (N : Set (Space μ D')))
    (h : ∀ (a : D.alg.carrier) (ξ : Lp D'.alg.carrier 2 μ),
      columnIn μ D' (diagonal μ D' (f.toHom a) ξ) ∈ N)
    (z : reducedCarrier μ D) (x : Space μ D') :
    leftOp μ D' (universalReducedHaarMap μ f.toHom f.equivariant z) x ∈ N := by
  refine isClosed_property (denseRange_universalRegularHaarComparison D.alg.action μ)
    (hN.preimage (continuous_leftOp_push μ f x)) (fun g => ?_) z
  refine isClosed_property (denseRange_columnIn μ D')
    (hN.preimage (continuous_leftOp_vector μ _)) (fun ξ => ?_) x
  change leftOp μ D' (universalReducedHaarMap μ f.toHom f.equivariant
    (universalRegularHaarComparison D.alg.action μ g)) (columnIn μ D' ξ) ∈ N
  rw [universalReducedHaarMap_apply, leftOp_comparison_columnIn]
  refine integral_mem_closed μ N hN _ ?_
  have hm : ∀ᵐ t ∂μ, (show Lp D'.alg.carrier 1 μ from
      HaarCrossedProduct.mapCoefficients f.toHom.toNonUnitalAlgHom
        (continuous_nonUnitalCStarHom f.toHom) f.equivariant g) t =
      f.toHom ((show Lp D.alg.carrier 1 μ from g) t) :=
    ContinuousLinearMap.coeFn_compLpL _ _
  filter_upwards [hm] with t ht
  exact (congrArg (fun a => columnIn μ D' (diagonal μ D' a (shift μ D' t ξ)) ∈ N) ht).mpr (h _ _)

end Bost.Criterion.Gamma.Regular
