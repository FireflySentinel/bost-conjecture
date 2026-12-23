module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarCanonicalAdjointable
public import Bost.LocallyCompact.HaarLinkingCompactAction

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local notation "X" => E.hilbert.V
local notation "D" => E.linkingModule
local notation "Q" => HilbertModule.nonUnitalStandard (B := B)
local notation "K" => E.CompactEndomorphismAlgebra
local notation "K₀" => CompactEndomorphismAlgebra (D)

def compactModuleKernel (a : G → K) (x : G → X) (p : G × G) : X :=
  (E.compactEndomorphism (a p.1)).val (E.act p.1 (x (p.1⁻¹*p.2)))

theorem integrable_compactModuleKernel (a : Lp K 1 μ) (x : Lp X 1 μ) :
    Integrable (E.compactModuleKernel a x) (μ.prod μ) := by
  let F (p : G × G) := (E.compactEndomorphism (a p.1)).val (E.act p.1 (x p.2))
  have ha := L1.integrable_coeFn a
  have hx := L1.integrable_coeFn x
  have ha' := ha.1.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_fst
  have hx' := hx.1.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_snd
  have hAct := E.continuous_act.comp_aestronglyMeasurable (measurable_fst.aestronglyMeasurable.prodMk hx')
  have hEval : Continuous fun p : K × X => (E.compactEndomorphism p.1).val p.2 :=
    ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).clm_apply continuous_snd
  have hF : Integrable F (μ.prod μ) := (ha.norm.mul_prod hx.norm).mono'
    (hEval.comp_aestronglyMeasurable (ha'.prodMk hAct))
    (ae_of_all _ fun p => by
      change ‖(E.compactEndomorphism (a p.1)).val (E.act p.1 (x p.2))‖ ≤ ‖a p.1‖*‖x p.2‖
      exact (((E.compactEndomorphism (a p.1)).val).le_opNorm _).trans_eq (by rw [(E.act p.1).norm_map]; rfl))
  exact (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable hF

def haarCompactModuleConvolution (a : Lp K 1 μ) (x : Lp X 1 μ) : Lp X 1 μ :=
  (memLp_one_iff_integrable.mpr (E.integrable_compactModuleKernel μ a x).integral_prod_right).toLp
    (fun t => ∫ g, E.compactModuleKernel a x (g,t) ∂μ)

theorem haarCompactModuleConvolution_ae (a : Lp K 1 μ) (x : Lp X 1 μ) :
    E.haarCompactModuleConvolution μ a x=ᵐ[μ] fun t =>
      ∫ g, E.compactModuleKernel a x (g,t) ∂μ :=
  MemLp.coeFn_toLp _

private theorem compactUpper_mul_linkingCreation (a : K) (x : X) :
    E.compactUpperCornerHom a * E.linkingCreationCompact x=
      E.linkingCreationCompact ((E.compactEndomorphism a).val x) := by
  apply (D).compactEndomorphism_injective
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  let F := E.hilbert.directSumCoordinates (Q)
  apply F.injective
  change ((E.compactEndomorphism a).val (E.hilbert.right (F z).2 x), (0 : B))=
    (E.hilbert.right (F z).2 ((E.compactEndomorphism a).val x),0)
  exact Prod.ext ((E.hilbert.isAdjoint_star (E.compactEndomorphism a)).rightLinear x (F z).2) rfl

local notation "Y" => NormContinuousEndomorphismAlgebra (D)
local notation "λ₁" => normContinuousEndomorphismAction (D)
local notation "ι" => compactEndomorphismsInclusion (D)
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "ρₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le (ρ)
local notation "P" => haarRegularCovariant λ₁ μ (ρₙ) (hρ)
local notation "J" => E.haarCanonicalRectangularVector μ

private theorem compactUpper_convolution_linkingCoefficients (a : Lp K 1 μ) (x : Lp X 1 μ) :
    E.haarCompactUpperCrossedCoefficient μ a * E.haarLinkingInclusion μ (E.haarLinkingCoefficients μ x)=
      E.haarLinkingInclusion μ (E.haarLinkingCoefficients μ (E.haarCompactModuleConvolution μ a x)) := by
  let L : K₀ →L[ℂ] Y :=
    (((ι).toNonUnitalAlgHom : K₀ →ₗ[ℂ] Y).mkContinuous 1
      (fun z => ((D).norm_compactEndomorphismsInclusion z).le.trans_eq (one_mul _).symm))
  let F := L.comp E.linkingCreationCompactCLM
  let u := E.haarCompactUpperCrossedCoefficient μ a
  let v := E.haarLinkingInclusion μ (E.haarLinkingCoefficients μ x)
  let z := E.haarCompactModuleConvolution μ a x
  let w := E.haarLinkingInclusion μ (E.haarLinkingCoefficients μ z)
  have hv : (v : G → Y)=ᵐ[μ] fun g => (ι) (E.linkingCreationCompact (x g)) :=
    (E.haarLinkingInclusion_ae μ (E.haarLinkingCoefficients μ x)).trans
      ((E.haarLinkingCoefficients_ae μ x).fun_comp (ι))
  have hw : (w : G → Y)=ᵐ[μ] fun g => F (z g) :=
    (E.haarLinkingInclusion_ae μ (E.haarLinkingCoefficients μ z)).trans
      ((E.haarLinkingCoefficients_ae μ z).fun_comp (ι))
  apply HaarCrossedProduct.ext
  filter_upwards [HaarCrossedProduct.coe_mul u v,hw,E.haarCompactModuleConvolution_ae μ a x,
    (E.integrable_compactModuleKernel μ a x).prod_left_ae] with t huv hw' hz hI
  change (u*v : HaarCrossedProduct λ₁ μ) t=w t
  rw [huv,hw',show z t=∫ g, E.compactModuleKernel a x (g,t) ∂μ from hz,← F.integral_comp_comm hI]
  apply integral_congr_ae
  filter_upwards [E.haarCompactUpperCrossedCoefficient_ae μ a,
    ((quasiMeasurePreserving_mul_right μ t).comp (quasiMeasurePreserving_inv μ)).ae hv] with g hu' hv'
  change u g * (λ₁) g (v (g⁻¹*t))=F (E.compactModuleKernel a x (g,t))
  rw [show u g=(ι) (E.compactUpperCornerHom (a g)) from hu',hv',
    ← (D).compactEndomorphismsInclusion_equivariant,(E).linkingCreationCompact_equivariant,
    ← map_mul,E.compactUpper_mul_linkingCreation]
  rfl

theorem exists_haarCompactModuleConvolutionOperator (a : Lp K 1 μ) :
    ∃ S : (E.haarCanonicalRectangularModule μ).V →L[ℂ] (E.haarCanonicalRectangularModule μ).V,
      S ∈ (E.haarCanonicalRectangularModule μ).compactOperators ∧
      ∀ x, S ((J) x)=(J) (E.haarCompactModuleConvolution μ a x) := by
  obtain ⟨S,hS,hApply⟩ := E.exists_haarCompactUpperOperator μ a
  refine ⟨S,?_,fun x => ?_⟩
  · change S ∈ ((E.haarCompactLinkingRectangularModule μ).changeCoefficients
      (E.haarReducedRightCoefficientEquiv μ)).compactOperators
    rw [HilbertModule.changeCoefficients_compactOperators]
    exact hS
  change S (E.haarCompactLinkingRectangularVectorCLM μ x)=
    E.haarCompactLinkingRectangularVectorCLM μ (E.haarCompactModuleConvolution μ a x)
  rw [E.haarCompactLinkingRectangularVectorCLM_apply,E.haarCompactLinkingRectangularVectorCLM_apply]
  apply Subtype.ext
  rw [hApply,E.haarCompactUpperIntegratedCLM_eq_regular,E.haarCompactLinkingRectangularVector_val,
    E.haarCompactLinkingRectangularVector_val,← map_mul,E.compactUpper_convolution_linkingCoefficients]

end Bost.Analytic.EquivariantHilbertModule
