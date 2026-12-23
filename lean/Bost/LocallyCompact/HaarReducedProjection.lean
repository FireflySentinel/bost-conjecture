module

public import Bost.LocallyCompact.HaarCanonicalAdjointableDescentHom
public import Bost.Analytic.EquivariantHilbertModuleProjection
public import Bost.Analytic.DenseHilbertModuleEquivalence

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    (P : E.hilbert.adjointable) (hP : ∀ g, E.translate g P=P)
    (hIdem : P*P=P)
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "M" => E.hilbert
local notation "S" => E.fixedEquivariantModule P hP
local notation "X" => HilbertModule.V (M)
local notation "Y" => HilbertModule.V (EquivariantHilbertModule.hilbert (S))

local instance projectedRealX : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance projectedRealY : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y
local instance projectedTowerX : IsScalarTower ℝ ℂ X := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance projectedTowerY : IsScalarTower ℝ ℂ Y := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

def fixedSectionInclusion : Lp Y 1 μ →L[ℂ] Lp X 1 μ :=
  ((M).fixedVectors P).subtypeL.compLpL 1 μ

private def projectSectionToFixed : Lp X 1 μ →L[ℂ] Lp Y 1 μ :=
  ((M).projectToFixed P hIdem).compLpL 1 μ

theorem apply_to_fixedSectionInclusion (x : Lp Y 1 μ) :
    P.val.compLpL 1 μ (E.fixedSectionInclusion P hP μ x)=E.fixedSectionInclusion P hP μ x := by
  let y := E.fixedSectionInclusion P hP μ x
  apply Lp.ext
  filter_upwards [P.val.coeFn_compLpL y,((M).fixedVectors P).subtypeL.coeFn_compLpL x] with g hL hY
  have hx := ((M).mem_fixedVectors P (x g).val).mp (x g).property
  change P.val.compLpL 1 μ y g=y g
  rw [hL,show y g=(x g).val from hY]
  exact hx

private theorem fixedSectionInclusion_project (x : Lp X 1 μ) :
    E.fixedSectionInclusion P hP μ (E.projectSectionToFixed P hP hIdem μ x)=P.val.compLpL 1 μ x := by
  let y := E.projectSectionToFixed P hP hIdem μ x
  apply Lp.ext
  filter_upwards [((M).fixedVectors P).subtypeL.coeFn_compLpL y,
    ((M).projectToFixed P hIdem).coeFn_compLpL x,P.val.coeFn_compLpL x] with g hL hY hR
  change E.fixedSectionInclusion P hP μ y g=P.val.compLpL 1 μ x g
  rw [hL,hR,show y g=(M).projectToFixed P hIdem (x g) from hY]
  rfl

theorem haarL1Pairing_fixedSectionInclusion (x y : Lp Y 1 μ) :
    E.haarL1Pairing μ (E.fixedSectionInclusion P hP μ x) (E.fixedSectionInclusion P hP μ y) =
      (S).haarL1Pairing μ x y := by
  let a := E.fixedSectionInclusion P hP μ x
  let b := E.fixedSectionInclusion P hP μ y
  apply HaarCrossedProduct.ext
  filter_upwards [E.haarL1Pairing_ae μ a b,(S).haarL1Pairing_ae μ x y] with t h₁ h₂
  change E.haarL1Pairing μ a b t=(S).haarL1Pairing μ x y t
  rw [h₁,h₂]
  apply integral_congr_ae
  filter_upwards [((M).fixedVectors P).subtypeL.coeFn_compLpL x,
    (quasiMeasurePreserving_mul_right μ t).ae (((M).fixedVectors P).subtypeL.coeFn_compLpL y)]
    with g hx hy
  change β g⁻¹ ((M).inner (a g) (b (g*t))) =
    β g⁻¹ ((M).inner (x g).val (y (g*t)).val)
  rw [show a g=(x g).val from hx,show b (g*t)=(y (g*t)).val from hy]

local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ
local instance projectionReducedCStar : NonUnitalCStarAlgebra ↥(Bᵣ) := universalReducedHaarCStarAlgebra β μ
local instance projectionReducedOrder : PartialOrder ↥(Bᵣ) := CStarAlgebra.spectralOrder _
local instance projectionReducedStarOrder : StarOrderedRing ↥(Bᵣ) := CStarAlgebra.spectralOrderedRing _
local notation "Mᵣ" => E.haarCanonicalRectangularModule μ
local notation "Sᵣ" => haarCanonicalRectangularModule (S) μ
local notation "J" => E.haarCanonicalRectangularVector μ
local notation "J₀" => haarCanonicalRectangularVector (S) μ

def haarReducedProjection : (Mᵣ).adjointable :=
  E.haarCanonicalDescendedAdjointable μ P (E.mem_normContinuousEndomorphisms_of_fixed hP)

theorem haarReducedProjection_idempotent :
    E.haarReducedProjection P hP μ * E.haarReducedProjection P hP μ = E.haarReducedProjection P hP μ := by
  let I := E.mkNormContinuousEndomorphism P (E.mem_normContinuousEndomorphisms_of_fixed hP)
  have hI : I*I=I := Subtype.ext hIdem
  let j := E.haarCanonicalAdjointableDescentHom μ
  have h := E.haarCanonicalAdjointableDescentHom_apply μ P (E.mem_normContinuousEndomorphisms_of_fixed hP)
  change j I=E.haarReducedProjection P hP μ at h
  rw [← h,← map_mul,hI]

local notation "Pᵣ" => E.haarReducedProjection P hP μ
local notation "Fᵣ" => HilbertModule.fixedHilbertModule (Mᵣ) (Pᵣ)

theorem haarReducedProjection_selfAdjoint (hStar : IsSelfAdjoint P) : IsSelfAdjoint (Pᵣ) := by
  let I := E.mkNormContinuousEndomorphism P (E.mem_normContinuousEndomorphisms_of_fixed hP)
  have hI : IsSelfAdjoint I := Subtype.ext hStar.star_eq
  have h := E.haarCanonicalAdjointableDescentHom_apply μ P (E.mem_normContinuousEndomorphisms_of_fixed hP)
  rw [← show E.haarCanonicalAdjointableDescentHom μ I=(Pᵣ) from h]
  exact hI.map (E.haarCanonicalAdjointableDescentHom μ)

def haarReducedFixedSection (x : Lp Y 1 μ) : (Fᵣ).V :=
  ⟨(J) (E.fixedSectionInclusion P hP μ x),((Mᵣ).mem_fixedVectors _ _).mpr (by
    change (E.haarCanonicalDescendedAdjointable μ P (E.mem_normContinuousEndomorphisms_of_fixed hP)).val _ = _
    rw [E.haarCanonicalDescendedAdjointable_apply_haar,E.apply_to_fixedSectionInclusion P hP μ])⟩

theorem haarReducedFixedSection_inner (x y : Lp Y 1 μ) :
    (Fᵣ).inner (E.haarReducedFixedSection P hP μ x) (E.haarReducedFixedSection P hP μ y) =
      (Sᵣ).inner ((J₀) x) ((J₀) y) := by
  change (Mᵣ).inner ((J) (E.fixedSectionInclusion P hP μ x))
    ((J) (E.fixedSectionInclusion P hP μ y))=(Sᵣ).inner ((J₀) x) ((J₀) y)
  rw [E.haarCanonicalRectangularVector_inner,(S).haarCanonicalRectangularVector_inner,
    E.haarL1Pairing_fixedSectionInclusion P hP μ]

theorem denseRange_haarReducedFixedSection :
    DenseRange (E.haarReducedFixedSection P hP μ) := by
  let L := (Mᵣ).projectToFixed (Pᵣ) (E.haarReducedProjection_idempotent P hP hIdem μ)
  have hL := (Mᵣ).projectToFixed_surjective (Pᵣ) (E.haarReducedProjection_idempotent P hP hIdem μ)
  refine (hL.denseRange.comp (E.denseRange_haarCanonicalRectangularVector μ) L.continuous).mono ?_
  rintro _ ⟨x,rfl⟩
  refine ⟨E.projectSectionToFixed P hP hIdem μ x,Subtype.ext ?_⟩
  change (J) (E.fixedSectionInclusion P hP μ (E.projectSectionToFixed P hP hIdem μ x)) =
    (Pᵣ).val ((J) x)
  rw [E.fixedSectionInclusion_project P hP hIdem μ,haarReducedProjection,E.haarCanonicalDescendedAdjointable_apply_haar]

def haarReducedFixedModuleEquiv : (Sᵣ).V ≃ₗᵢ[ℂ] (Fᵣ).V :=
  HilbertModule.equivalenceOfSpanningFamily (Sᵣ) (Fᵣ) (J₀) (E.haarReducedFixedSection P hP μ)
    (((S).denseRange_haarCanonicalRectangularVector μ).mono Submodule.subset_span)
    ((E.denseRange_haarReducedFixedSection P hP hIdem μ).mono Submodule.subset_span)
    (E.haarReducedFixedSection_inner P hP μ)

theorem haarReducedFixedModuleEquiv_apply (x : Lp Y 1 μ) :
    E.haarReducedFixedModuleEquiv P hP hIdem μ ((J₀) x)=E.haarReducedFixedSection P hP μ x :=
  HilbertModule.equivalenceOfSpanningFamily_apply _ _ _ _ _ _ _ x

theorem haarReducedFixedModuleEquiv_inner (x y : (Sᵣ).V) :
    (Fᵣ).inner (E.haarReducedFixedModuleEquiv P hP hIdem μ x)
      (E.haarReducedFixedModuleEquiv P hP hIdem μ y)=(Sᵣ).inner x y :=
  HilbertModule.equivalenceOfSpanningFamily_inner _ _ _ _ _ _ _ x y

theorem haarReducedFixedModuleEquiv_right (x : (Sᵣ).V) (b : Bᵣ) :
    E.haarReducedFixedModuleEquiv P hP hIdem μ ((Sᵣ).right b x) =
      (Fᵣ).right b (E.haarReducedFixedModuleEquiv P hP hIdem μ x) :=
  HilbertModule.equivalenceOfSpanningFamily_right _ _ _ _ _ _ _ x b

end Bost.Analytic.EquivariantHilbertModule
