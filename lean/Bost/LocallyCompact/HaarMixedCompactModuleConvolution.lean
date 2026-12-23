module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarCompactModuleConvolution
public import Bost.LocallyCompact.HaarDirectSumPairing
public import Bost.Analytic.HilbertModuleMixedCorners
public import Bost.Analytic.DenseHilbertModuleEquivalence
public import Bost.LocallyCompact.CompactMultiplierAlgebra

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E F : EquivariantHilbertModule β) [E.StronglyContinuous] [F.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local notation "X" => E.hilbert.V
local notation "Y" => F.hilbert.V
local notation "D" => HilbertModule.directSumEquivariant E F
local notation "Z" => HilbertModule.V (EquivariantHilbertModule.hilbert (D))
local notation "S" => WithCStarModule.equivL ℂ (A := Bᵐᵒᵖ) (E := X × Y)
local notation "K" => F.hilbert.mixedCompactOperators E.hilbert
local notation "L" => CompactEndomorphismAlgebra (D)

local instance mixedRealX : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance mixedRealY : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y
local instance mixedRealZ : NormedSpace ℝ Z := NormedSpace.restrictScalars ℝ ℂ Z
local instance mixedTowerX : IsScalarTower ℝ ℂ X := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance mixedTowerY : IsScalarTower ℝ ℂ Y := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance mixedTowerZ : IsScalarTower ℝ ℂ Z := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

def mixedCompactAsBlock (a : K) : L :=
  let R := E.hilbert.offDiagonalEmbedding F.hilbert a.val
  have hR := E.hilbert.offDiagonalEmbedding_mem_compact F.hilbert a.property
  (D).mkCompactEndomorphism ⟨R,(D).hilbert.compactOperators_le_adjointable hR⟩ hR

def mixedCompactBlockCLM : K →L[ℂ] L :=
  ({ toFun := E.mixedCompactAsBlock F
     map_add' := fun x y => (D).compactEndomorphism_injective (Subtype.ext
       (map_add (E.hilbert.offDiagonalEmbedding F.hilbert) x.val y.val))
     map_smul' := fun r x => (D).compactEndomorphism_injective (Subtype.ext
       (map_smul (E.hilbert.offDiagonalEmbedding F.hilbert) r x.val)) } : K →ₗ[ℂ] L).mkContinuous
    ‖E.hilbert.offDiagonalEmbedding F.hilbert‖ (fun x =>
      (E.hilbert.offDiagonalEmbedding F.hilbert).le_opNorm x.val)

def sectionBlockSecond : Lp Y 1 μ →L[ℂ] Lp Z 1 μ :=
  ((S).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ X Y)).compLpL 1 μ

private theorem sectionBlockSecond_ae (x : Lp Y 1 μ) :
    (E.sectionBlockSecond F μ x : G → Z)=ᵐ[μ] fun g => (S).symm (0,x g) :=
  ((S).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ X Y)).coeFn_compLpL x

private theorem first_sectionBlockSecond (x : Lp Y 1 μ) :
    E.haarDirectSumFirst F μ (E.sectionBlockSecond F μ x)=0 := by
  apply Lp.ext
  filter_upwards [E.haarDirectSumFirst_ae F μ (E.sectionBlockSecond F μ x),
    E.sectionBlockSecond_ae F μ x,Lp.coeFn_zero X 1 μ] with g h₁ h₂ h₃
  change E.haarDirectSumFirst F μ (E.sectionBlockSecond F μ x) g=(0 : Lp X 1 μ) g
  rw [h₁,h₂,h₃,ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem second_sectionBlockSecond (x : Lp Y 1 μ) :
    E.haarDirectSumSecond F μ (E.sectionBlockSecond F μ x)=x := by
  apply Lp.ext
  filter_upwards [E.haarDirectSumSecond_ae F μ (E.sectionBlockSecond F μ x),
    E.sectionBlockSecond_ae F μ x] with g h₁ h₂
  change E.haarDirectSumSecond F μ (E.sectionBlockSecond F μ x) g=x g
  rw [h₁,h₂,ContinuousLinearEquiv.apply_symm_apply]

def haarMixedCompactModuleConvolution (a : Lp K 1 μ) (x : Lp Y 1 μ) : Lp X 1 μ :=
  E.haarDirectSumFirst F μ ((D).haarCompactModuleConvolution μ
    ((E.mixedCompactBlockCLM F).compLpL 1 μ a) (E.sectionBlockSecond F μ x))

theorem haarMixedCompactModuleConvolution_ae (a : Lp K 1 μ) (x : Lp Y 1 μ) :
    E.haarMixedCompactModuleConvolution F μ a x=ᵐ[μ] fun t =>
      ∫ g, (a g).val (F.act g (x (g⁻¹*t))) ∂μ := by
  let f := (E.mixedCompactBlockCLM F).compLpL 1 μ a
  let y := E.sectionBlockSecond F μ x
  let P := (ContinuousLinearMap.fst ℂ X Y).comp (S).toContinuousLinearMap
  filter_upwards [E.haarDirectSumFirst_ae F μ ((D).haarCompactModuleConvolution μ f y),
    (D).haarCompactModuleConvolution_ae μ f y,((D).integrable_compactModuleKernel μ f y).prod_left_ae]
    with t h₁ h₂ hInt
  change E.haarDirectSumFirst F μ ((D).haarCompactModuleConvolution μ f y) t=_
  rw [h₁,h₂]
  change P (∫ g, (D).compactModuleKernel f y (g,t) ∂μ)=_
  rw [← P.integral_comp_comm hInt]
  apply integral_congr_ae
  filter_upwards [(E.mixedCompactBlockCLM F).coeFn_compLpL a,
    ((quasiMeasurePreserving_mul_right μ t).comp (quasiMeasurePreserving_inv μ)).ae
      (E.sectionBlockSecond_ae F μ x)] with g hf hy
  change ((S) (((D).compactEndomorphism (f g)).val ((D).act g (y (g⁻¹*t))))).1=
    (a g).val (F.act g (x (g⁻¹*t)))
  rw [show f g=E.mixedCompactAsBlock F (a g) from hf,
    show y (g⁻¹*t)=(S).symm (0,x (g⁻¹*t)) from hy]
  change ((S) (E.hilbert.offDiagonalEmbedding F.hilbert (a g).val
    ((D).act g ((S).symm (0,x (g⁻¹*t)))))).1=_
  rw [E.hilbert.offDiagonalEmbedding_apply F.hilbert] <;> rfl

local notation "Eᵣ" => E.haarCanonicalRectangularModule μ
local notation "Fᵣ" => F.haarCanonicalRectangularModule μ
local notation "Dᵣ" => haarCanonicalRectangularModule (D) μ
local notation "U" => E.haarReducedDirectSumEquiv F μ
local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ
local instance reducedCstar : NonUnitalCStarAlgebra ↥(Bᵣ) := universalReducedHaarCStarAlgebra β μ
local instance reducedOrder : PartialOrder ↥(Bᵣ) := CStarAlgebra.spectralOrder _
local instance reducedStarOrder : StarOrderedRing ↥(Bᵣ) := CStarAlgebra.spectralOrderedRing _

local notation "Sᵣ" => WithCStarModule.equivL ℂ (A := (Subtype fun x => x ∈ (Bᵣ))ᵐᵒᵖ) (E := HilbertModule.V (Eᵣ) × HilbertModule.V (Fᵣ))
local notation "J₁" => E.haarCanonicalRectangularVector μ
local notation "J₂" => F.haarCanonicalRectangularVector μ
local notation "J" => haarCanonicalRectangularVector (D) μ

theorem exists_haarMixedCompactConvolutionOperator (a : Lp K 1 μ) :
    ∃ T : (Fᵣ).V →L[ℂ] (Eᵣ).V, T ∈ (Fᵣ).mixedCompactOperators (Eᵣ) ∧
      ∀ x, T ((J₂) x)=(J₁) (E.haarMixedCompactModuleConvolution F μ a x) := by
  let f := (E.mixedCompactBlockCLM F).compLpL 1 μ a
  obtain ⟨R,hR,hApply⟩ := (D).exists_haarCompactModuleConvolutionOperator μ f
  let Q := (U).toLinearIsometry.toContinuousLinearMap.comp
    (R.comp (U).symm.toLinearIsometry.toContinuousLinearMap)
  have hQ : Q ∈ ((Eᵣ).directSum (Fᵣ)).compactOperators :=
    HilbertModule.isometryEquiv_conj_mem_compact (Dᵣ) ((Eᵣ).directSum (Fᵣ)) (U)
      (E.haarReducedDirectSumEquiv_right F μ) (E.haarReducedDirectSumEquiv_inner F μ) hR
  let T := (Eᵣ).offDiagonalRestriction (Fᵣ) Q
  refine ⟨T,(Eᵣ).offDiagonalRestriction_mem_mixedCompact (Fᵣ) hQ,fun x => ?_⟩
  let y := E.sectionBlockSecond F μ x
  have hU : (U) ((J) y)=(Sᵣ).symm (0,(J₂) x) := by
    rw [E.haarReducedDirectSumEquiv_apply F μ]
    change (Sᵣ).symm ((J₁) (E.haarDirectSumFirst F μ y),(J₂) (E.haarDirectSumSecond F μ y))=_
    rw [show E.haarDirectSumFirst F μ y=0 from E.first_sectionBlockSecond F μ x,
      show E.haarDirectSumSecond F μ y=x from E.second_sectionBlockSecond F μ x,map_zero]
  change (Eᵣ).offDiagonalRestriction (Fᵣ) Q ((J₂) x)=_
  rw [(Eᵣ).offDiagonalRestriction_apply (Fᵣ)]
  change ((Sᵣ) ((U) (R ((U).symm ((Sᵣ).symm (0,(J₂) x)))))).1=_
  rw [← hU,LinearIsometryEquiv.symm_apply_apply,hApply,E.haarReducedDirectSumEquiv_apply F μ] <;> rfl

theorem mixedCompact_of_haarConvolution_on_dense {I V : Type*} [TopologicalSpace V]
    (j : I → V) (hj : DenseRange j) (Φ : V → ((Fᵣ).V →L[ℂ] (Eᵣ).V)) (hΦ : Continuous Φ)
    (hConv : ∀ x, ∃ a : Lp K 1 μ, ∀ y,
      Φ (j x) ((J₂) y) = (J₁) (E.haarMixedCompactModuleConvolution F μ a y)) (x : V) :
    Φ x ∈ (Fᵣ).mixedCompactOperators (Eᵣ) := by
  refine hj.induction_on x ((Submodule.isClosed_topologicalClosure _).preimage hΦ) ?_
  intro z
  obtain ⟨a,ha⟩ := hConv z
  obtain ⟨T,hT,hTa⟩ := E.exists_haarMixedCompactConvolutionOperator F μ a
  have he : Φ (j z)=T := by
    apply ContinuousLinearMap.ext
    intro y
    exact (F.denseRange_haarCanonicalRectangularVector μ).induction_on y
      (isClosed_eq (Φ (j z)).continuous T.continuous) (fun b => (ha b).trans (hTa b).symm)
  rwa [he]

end Bost.Analytic.EquivariantHilbertModule
