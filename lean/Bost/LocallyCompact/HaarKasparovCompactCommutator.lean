module

public import Bost.LocallyCompact.HaarRegularMeasure
public import Bost.Analytic.CornerKasparovCycle

public import Bost.LocallyCompact.HaarKasparovLinkingCoefficients
public import Bost.LocallyCompact.HaarLinkingCompactAction
public import Bost.LocallyCompact.HaarLinkingDefectIdentities
public import Bost.LocallyCompact.HaarCompactCoefficientBridge
public import Bost.LocallyCompact.HaarDescentCompactKernel
public import Bost.LocallyCompact.HaarRegularDefects

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact EquivariantHilbertModule

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local notation "E" => c.E
local notation "D" => c.E.linkingModule
local notation "Y" => c.E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "λ₁" => c.E.linkingModule.normContinuousEndomorphismAction
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "ρₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le (ρ)
local notation "P" => haarRegularCovariant λ₁ μ (ρₙ) (hρ)
local notation "π" => c.toKasparovCycle.haarLeftLinkingCoefficient
local notation "p₀" => CovariantRepresentation.representation (P) c.E.linkingFirstMultiplier
local notation "q₀" => CovariantRepresentation.representation (P) c.E.linkingSecondMultiplier
local notation "S" => c.E.reducedCompactLinkingAlgebra μ
local notation "U" => restrictedRectangularCorner (p₀) (q₀) S


def linkingLeftHaarMap : HaarCrossedProduct α μ →ₙₐ[ℂ] HaarCrossedProduct λ₁ μ :=
  HaarCrossedProduct.mapCoefficients (α := α) (β := λ₁) (μ := μ) (π).toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom (A := A) (B := Y) (π)) c.toKasparovCycle.haarLeftLinkingCoefficient_equivariant

def compactCommutatorCoefficient (f : HaarCrossedProduct α μ) :=
  (E).compactCoefficientL1 μ (c.haarCompactCommutatorL1 μ (⇑f) f.integrable)

omit [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
private theorem diagonalCommutatorHaarL1_linking
    (hF : Continuous fun g : G => (E).translate g c.operator) (f : HaarCrossedProduct α μ) :
    diagonalCommutatorHaarL1 μ ((E).firstLinkingMultiplier c.operator hF) (c.linkingLeftHaarMap μ f) =
      (E).haarCompactUpperCrossedCoefficient μ (c.compactCommutatorCoefficient μ f) := by
  let F := (E).firstLinkingMultiplier c.operator hF
  let f₁ := c.linkingLeftHaarMap μ f
  let f₂ := c.compactCommutatorCoefficient μ f
  have hf₁ := HaarCrossedProduct.coe_mapCoefficients (α := α) (β := λ₁) (π).toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom (A := A) (B := Y) (π)) c.toKasparovCycle.haarLeftLinkingCoefficient_equivariant f
  have hf₂ := ((E).compactCoefficientL1_ae μ (c.haarCompactCommutatorL1 μ (⇑f) f.integrable)).trans
    (c.haarCompactCommutatorL1_ae μ (⇑f) f.integrable)
  apply HaarCrossedProduct.ext
  filter_upwards [diagonalCommutatorHaarL1_ae μ F f₁, hf₁, (E).haarCompactUpperCrossedCoefficient_ae μ f₂, hf₂]
    with g hg hg₁ hg₂ hg₃
  change diagonalCommutatorHaarL1 μ F f₁ g = (E).haarCompactUpperCrossedCoefficient μ f₂ g
  change f₁ g = (π) (f g) at hg₁
  rw [hg,hg₁,hg₂]
  exact (E).firstLinkingMultiplier_twistedCommutator_eq_compactUpper c.operator
    (c.toKasparovCycle.leftAdjointableCoefficient (f g)) hF
    (c.toKasparovCycle.leftAdjointableCoefficient_continuous (f g)) g (f₂ g) hg₃

theorem haarRegularCommutator_eq_compact
    (hF : Continuous fun g : G => (E).translate g c.operator) (f : HaarCrossedProduct α μ) :
    let F := (P).representation ((E).firstLinkingMultiplier c.operator hF)
    let T := (P).integratedHaarAlgHom μ (c.linkingLeftHaarMap μ f)
    F*T-T*F = (E).haarCompactUpperIntegratedCLM μ (c.compactCommutatorCoefficient μ f) := by
  let F := (E).firstLinkingMultiplier c.operator hF
  let a := c.linkingLeftHaarMap μ f
  let b := c.compactCommutatorCoefficient μ f
  change (P).representation F * (P).integratedHaarAlgHom μ a - (P).integratedHaarAlgHom μ a * (P).representation F =
    (E).haarCompactUpperIntegratedCLM μ b
  calc
    _ = (P).integratedHaarAlgHom μ (diagonalCommutatorHaarL1 μ F a) :=
      (diagonalCommutatorHaarL1_integrated (β := λ₁) μ (ρ) F a).symm
    _ = (P).integratedHaarAlgHom μ ((E).haarCompactUpperCrossedCoefficient μ b) :=
      congrArg ((P).integratedHaarAlgHom μ) (c.diagonalCommutatorHaarL1_linking μ hF f)
    _ = _ := ((E).haarCompactUpperIntegratedCLM_eq_regular μ b).symm

theorem compactCornerAction_of_eq {A₀ : Type*} [CStarAlgebra A₀] [PartialOrder A₀] [StarOrderedRing A₀]
    (p q : A₀) (hq : IsSelfAdjoint q) (S₁ : NonUnitalStarSubalgebra ℂ A₀) (hS : IsClosed (S₁ : Set A₀))
    {a b : A₀} (h : a = b)
    (hb : ∃ T : ↥(restrictedRectangularCorner p q S₁) →L[ℂ] ↥(restrictedRectangularCorner p q S₁),
      T ∈ (restrictedRectangularHilbertModule p q hq S₁ hS).compactOperators ∧
      ∀ x : ↥(restrictedRectangularCorner p q S₁), (T x).val = b*x.val) :
    ∃ T : ↥(restrictedRectangularCorner p q S₁) →L[ℂ] ↥(restrictedRectangularCorner p q S₁),
      T ∈ (restrictedRectangularHilbertModule p q hq S₁ hS).compactOperators ∧
      ∀ x : ↥(restrictedRectangularCorner p q S₁), (T x).val = a*x.val := h.symm ▸ hb

local notation "CompactAction" => CornerHasCompactAction (p₀) (q₀)
  (Analytic.EquivariantHilbertModule.regularLinkingSecondProjection_star E μ) S (Analytic.EquivariantHilbertModule.isClosed_reducedCompactLinkingAlgebra E μ)

theorem haarRegularCommutator_has_compactAction
    (hF : Continuous fun g : G => (E).translate g c.operator) (f : HaarCrossedProduct α μ) :
    let F := (P).representation ((E).firstLinkingMultiplier c.operator hF)
    let T := (P).integratedHaarAlgHom μ (c.linkingLeftHaarMap μ f)
    (CompactAction) (F*T-T*F) :=
  compactCornerAction_of_eq (p₀) (q₀) ((E).regularLinkingSecondProjection_star μ) S
    ((E).isClosed_reducedCompactLinkingAlgebra μ) (c.haarRegularCommutator_eq_compact μ hF f)
    ((E).exists_haarCompactUpperOperator μ (c.compactCommutatorCoefficient μ f))

def compactLocalizedCoefficient (R : (E).hilbert.adjointable)
    (hR : ∀ a, R.val*c.representation a ∈ (E).hilbert.compactOperators) (f : HaarCrossedProduct α μ) :=
  (E).compactCoefficientL1 μ (c.haarFixedDefectL1 R.val hR μ (⇑f) f.integrable)

omit [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
private theorem leftMultiplierHaarL1_linking (R : (E).hilbert.adjointable)
    (hR : ∀ a, R.val*c.representation a ∈ (E).hilbert.compactOperators)
    (hR₀ : Continuous fun g : G => (E).translate g R) (f : HaarCrossedProduct α μ) :
    leftMultiplierL1 μ (ContinuousLinearMap.mul ℂ Y ((E).firstLinkingMultiplier R hR₀)) (c.linkingLeftHaarMap μ f) =
      (E).haarCompactUpperCrossedCoefficient μ (c.compactLocalizedCoefficient μ R hR f) := by
  let R₀ := (E).firstLinkingMultiplier R hR₀
  let f₁ := c.linkingLeftHaarMap μ f
  let f₂ := c.compactLocalizedCoefficient μ R hR f
  have hf₁ := (HaarCrossedProduct.coe_ofIntegrable (α := λ₁) (fun g => R₀*f₁ g)
    ((ContinuousLinearMap.mul ℂ Y R₀).integrable_comp f₁.integrable)).trans
    ((HaarCrossedProduct.coe_mapCoefficients (α := α) (β := λ₁) (π).toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom (A := A) (B := Y) (π)) c.toKasparovCycle.haarLeftLinkingCoefficient_equivariant f).fun_comp (R₀*·))
  have hf₂ := ((E).compactCoefficientL1_ae μ (c.haarFixedDefectL1 R.val hR μ (⇑f) f.integrable)).trans
    (c.haarFixedDefectL1_ae R.val hR μ (⇑f) f.integrable)
  apply HaarCrossedProduct.ext
  filter_upwards [hf₁, (E).haarCompactUpperCrossedCoefficient_ae μ f₂, hf₂] with g hg₁ hg₂ hg₃
  change leftMultiplierL1 μ (ContinuousLinearMap.mul ℂ Y R₀) f₁ g = (E).haarCompactUpperCrossedCoefficient μ f₂ g
  exact hg₁.trans (((E).firstLinkingMultiplier_mul_eq_compactUpper R
    (c.toKasparovCycle.leftAdjointableCoefficient (f g)) hR₀
    (c.toKasparovCycle.leftAdjointableCoefficient_continuous (f g)) (f₂ g) hg₃).trans hg₂.symm)

theorem haarRegularLocalization_eq_compact (R : (E).hilbert.adjointable)
    (hR : ∀ a, R.val*c.representation a ∈ (E).hilbert.compactOperators)
    (hR₀ : Continuous fun g : G => (E).translate g R) (f : HaarCrossedProduct α μ) :
    (P).representation ((E).firstLinkingMultiplier R hR₀) *
      (P).integratedHaarAlgHom μ (c.linkingLeftHaarMap μ f) =
        (E).haarCompactUpperIntegratedCLM μ (c.compactLocalizedCoefficient μ R hR f) := by
  let R₀ := (E).firstLinkingMultiplier R hR₀
  let f₁ := c.linkingLeftHaarMap μ f
  let f₂ := c.compactLocalizedCoefficient μ R hR f
  change (P).representation R₀ * (P).integratedHaarAlgHom μ f₁ = (E).haarCompactUpperIntegratedCLM μ f₂
  calc
    _ = (P).integratedHaarAlgHom μ (leftMultiplierL1 μ (ContinuousLinearMap.mul ℂ Y R₀) f₁) :=
      (regularDiagonalLeft_integrated (β := λ₁) μ (ρ) R₀ f₁).symm
    _ = (P).integratedHaarAlgHom μ ((E).haarCompactUpperCrossedCoefficient μ f₂) :=
      congrArg ((P).integratedHaarAlgHom μ) (c.leftMultiplierHaarL1_linking μ R hR hR₀ f)
    _ = _ := ((E).haarCompactUpperIntegratedCLM_eq_regular μ f₂).symm

theorem haarRegularLocalization_has_compactAction (R : (E).hilbert.adjointable)
    (hR : ∀ a, R.val*c.representation a ∈ (E).hilbert.compactOperators)
    (hR₀ : Continuous fun g : G => (E).translate g R) (f : HaarCrossedProduct α μ) :
    (CompactAction) ((P).representation ((E).firstLinkingMultiplier R hR₀) *
      (P).integratedHaarAlgHom μ (c.linkingLeftHaarMap μ f)) :=
  compactCornerAction_of_eq (p₀) (q₀) ((E).regularLinkingSecondProjection_star μ) S
    ((E).isClosed_reducedCompactLinkingAlgebra μ) (c.haarRegularLocalization_eq_compact μ R hR hR₀ f)
    ((E).exists_haarCompactUpperOperator μ (c.compactLocalizedCoefficient μ R hR f))

theorem haarRegularSquareDefect_has_compactAction
    (hF : Continuous fun g : G => (E).translate g c.operator) (f : HaarCrossedProduct α μ) :
    let T := (E).mkNormContinuousEndomorphism c.operator hF
    let R := (E).normContinuousEndomorphism (T*T-1)
    (CompactAction) ((P).representation ((E).firstLinkingMultiplier R
      ((E).normContinuousEndomorphism_continuous _)) *
      (P).integratedHaarAlgHom μ (c.linkingLeftHaarMap μ f)) :=
  c.haarRegularLocalization_has_compactAction μ ((E).normContinuousEndomorphism
      ((E).mkNormContinuousEndomorphism c.operator hF * (E).mkNormContinuousEndomorphism c.operator hF - 1))
    c.compact_square ((E).normContinuousEndomorphism_continuous _) f

theorem haarRegularAdjointDefect_has_compactAction
    (hF : Continuous fun g : G => (E).translate g c.operator) (f : HaarCrossedProduct α μ) :
    let T := (E).mkNormContinuousEndomorphism c.operator hF
    let R := (E).normContinuousEndomorphism (T - star T)
    (CompactAction) ((P).representation ((E).firstLinkingMultiplier R
      ((E).normContinuousEndomorphism_continuous _)) *
      (P).integratedHaarAlgHom μ (c.linkingLeftHaarMap μ f)) :=
  c.haarRegularLocalization_has_compactAction μ ((E).normContinuousEndomorphism
      ((E).mkNormContinuousEndomorphism c.operator hF - star ((E).mkNormContinuousEndomorphism c.operator hF)))
    c.compact_adjoint ((E).normContinuousEndomorphism_continuous _) f

end Bost.Analytic.ContinuousKasparovCycle
