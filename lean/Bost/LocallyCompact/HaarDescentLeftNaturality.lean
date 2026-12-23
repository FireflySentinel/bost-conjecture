module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.KasparovLeftCoefficientFunctor
public import Bost.LocallyCompact.HaarCanonicalDescentFormulas
public import Bost.LocallyCompact.HaarReducedFunctoriality

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact EquivariantHilbertModule

variable {G A B D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {δ : IsometricAction ℂ G D}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    [δ.PreservesStar] [δ.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (φ : D →⋆ₙₐ[ℂ] A) (hφG : ∀ g x, φ (δ g x)=α g (φ x))
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


attribute [local instance] cstarRing_starSubalgebra

local notation "cφ" => c.pullbackCoefficients φ (NonUnitalStarAlgHom.norm_apply_le φ) hφG
local notation "Lφ" => HaarCrossedProduct.mapCoefficients (α := δ) (β := α) (μ := μ)
  φ.toNonUnitalAlgHom (continuous_nonUnitalCStarHom φ) hφG
local notation "Rφ" => universalReducedHaarMap μ φ hφG
local notation "V" => c.E.hilbert.V
local notation "J" => c.E.haarCanonicalRectangularVector μ
local notation "Eᵣ" => c.E.haarCanonicalRectangularModule μ

theorem haarL1Left_pullbackCoefficients (f : HaarCrossedProduct δ μ) (x : Lp V 1 μ) :
    (cφ).haarL1Left μ f x=c.haarL1Left μ ((Lφ) f) x := by
  apply Lp.ext
  filter_upwards [(cφ).haarL1Left_ae μ f x,c.haarL1Left_ae μ ((Lφ) f) x] with k h₁ h₂
  rw [h₁,h₂]
  apply integral_congr_ae
  filter_upwards [HaarCrossedProduct.coe_mapCoefficients φ.toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom φ) hφG f] with g hg
  change c.representation (φ (f g)) (c.E.act g (x (g⁻¹*k))) =
    c.representation ((Lφ) f g) (c.E.act g (x (g⁻¹*k)))
  rw [hg]

variable [SeparableSpace B]
    (hF : Continuous fun g : G => c.E.translate g c.operator)

local notation "C" => c.haarUniversalOrdinaryKasparovCycle μ hF
local notation "Cφ" => haarUniversalOrdinaryKasparovCycle (cφ) μ hF

theorem haarUniversalOrdinaryKasparovCycle_pullbackCoefficients_haar
    (f : HaarCrossedProduct δ μ) (x : Lp V 1 μ) :
    (Cφ).representation (universalRegularHaarComparison δ μ f) ((J) x)=
      (C).representation ((Rφ) (universalRegularHaarComparison δ μ f)) ((J) x) := by
  calc
    _ = (J) ((cφ).haarL1Left μ f x) :=
      (cφ).haarUniversalOrdinaryKasparovCycle_representation_haar μ hF f x
    _ = (J) (c.haarL1Left μ ((Lφ) f) x) :=
      congrArg (J) (c.haarL1Left_pullbackCoefficients φ hφG μ f x)
    _ = (C).representation (universalRegularHaarComparison α μ ((Lφ) f)) ((J) x) :=
      (c.haarUniversalOrdinaryKasparovCycle_representation_haar μ hF ((Lφ) f) x).symm
    _ = _ := congrArg (fun a => (C).representation a ((J) x))
      (universalReducedHaarMap_apply μ φ hφG f).symm

theorem haarUniversalOrdinaryKasparovCycle_pullbackCoefficients_representation
    (a : UniversalReducedHaarCrossedProduct δ μ) :
    (show (Eᵣ).V →L[ℂ] (Eᵣ).V from (Cφ).representation a)=
      (C).representation ((Rφ) a) := by
  let P : ↥(UniversalReducedHaarCrossedProduct δ μ) →ₙₐ[ℂ] ((Eᵣ).V →L[ℂ] (Eᵣ).V) :=
    (Cφ).representation
  let Q : ↥(UniversalReducedHaarCrossedProduct α μ) →ₙₐ[ℂ] ((Eᵣ).V →L[ℂ] (Eᵣ).V) :=
    (C).representation
  have hP : Continuous P := AddMonoidHomClass.continuous_of_bound P 1
    (fun a => ((Cφ).representation_bound a).trans_eq (one_mul _).symm)
  have hQ : Continuous Q := AddMonoidHomClass.continuous_of_bound Q 1
    (fun a => ((C).representation_bound a).trans_eq (one_mul _).symm)
  change P a = Q ((Rφ) a)
  refine (denseRange_universalRegularHaarComparison δ μ).induction_on a
    (isClosed_eq hP (hQ.comp (continuous_universalReducedHaarMap μ φ hφG))) ?_
  intro f
  apply ContinuousLinearMap.ext
  intro x
  let b := universalRegularHaarComparison δ μ f
  change P b x = Q ((Rφ) b) x
  refine (c.E.denseRange_haarCanonicalRectangularVector μ).induction_on x
    (isClosed_eq (P b).continuous (Q ((Rφ) b)).continuous) ?_
  exact c.haarUniversalOrdinaryKasparovCycle_pullbackCoefficients_haar φ hφG μ hF f

end Bost.Analytic.ContinuousKasparovCycle
