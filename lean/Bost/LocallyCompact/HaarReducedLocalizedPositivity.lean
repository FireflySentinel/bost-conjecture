module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.Analytic.ClosedStarIdealQuotient
public import Bost.Analytic.KasparovProductCalkin
public import Bost.LocallyCompact.HaarCanonicalLeftMultiplier
public import Bost.LocallyCompact.HaarCanonicalCompactLocalization

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped CStarAlgebra

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact EquivariantHilbertModule

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (hF : Continuous fun g : G => c.E.translate g c.operator)

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local notation "E" => c.E
local notation "M" => haarCanonicalRectangularModule c.E μ
local notation "D" => NormContinuousEndomorphismAlgebra c.E
local notation "d" => c.haarUniversalOrdinaryKasparovCycle μ hF
local notation "Aᵣ" => UniversalReducedHaarCrossedProduct α μ
local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ

local instance positivityReducedLeft : NonUnitalCStarAlgebra ↥(Aᵣ) := universalReducedHaarCStarAlgebra α μ
local instance positivityReducedRight : NonUnitalCStarAlgebra ↥(Bᵣ) := universalReducedHaarCStarAlgebra β μ
local instance positivityContinuousOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance positivityContinuousStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _
local instance positivityOriginalOrder : PartialOrder (E).hilbert.adjointable := CStarAlgebra.spectralOrder _
local instance positivityOriginalStarOrder : StarOrderedRing (E).hilbert.adjointable := CStarAlgebra.spectralOrderedRing _
local instance positivityReducedOrder : PartialOrder (M).adjointable := CStarAlgebra.spectralOrder _
local instance positivityReducedStarOrder : StarOrderedRing (M).adjointable := CStarAlgebra.spectralOrderedRing _

local notation "Q" => HilbertModule.compactClosedStarIdeal c.E.hilbert
local notation "Qᵣ" => HilbertModule.compactClosedStarIdeal (M)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (Q)
local notation "qᵣ" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (Qᵣ)
local notation "i" => normContinuousEndomorphismsInclusion c.E
local notation "j" => haarCanonicalAdjointableDescentHom c.E μ
local notation "π₀" => c.leftNormContinuousCoefficient
local notation "πᵣ" => KasparovCycle.leftAdjointableCoefficient (d)

private theorem compact_sub_positivePart (z : D) (hz : IsSelfAdjoint z) (hPos : 0 ≤ (q) ((i) z)) :
    ((i) (z-z⁺)).val ∈ (E).hilbert.compactOperators := by
  let φ := ((q).comp (i)).toNonUnitalStarAlgHom
  have hφ : Continuous φ := continuous_nonUnitalCStarHom φ
  have hMap : φ z⁺=(φ z)⁺ := by
    rw [CFC.posPart_def,CFC.posPart_def]
    exact φ.map_cfcₙ (·⁺ : ℝ → ℝ) z (hφ := hφ) (ha := hz) (hφa := hz.map φ)
  apply ((E).hilbert.mem_compactIdeal _).mp
  apply (Q).quotientStarHom_eq_zero.mp
  change φ (z-z⁺)=0
  rw [map_sub,hMap,(CFC.posPart_eq_self _).mpr hPos,sub_self]

private theorem reducedLeftRepresentation_continuous : Continuous (πᵣ) := by
  have h := AddMonoidHomClass.continuous_of_bound (d).representation 1
    (fun b => ((d).representation_bound b).trans_eq (one_mul _).symm)
  exact h.subtype_mk (fun b => ((πᵣ) b).property)

private theorem reducedTruncatedPositivity (R : D) (hR : IsSelfAdjoint R)
    (hPos : ∀ a : A, 0 ≤ (q) ((i) (star ((π₀) a)*R*((π₀) a))))
    (f : HaarCrossedProduct α μ) (a : A) :
    0 ≤ (qᵣ) (star ((j) ((π₀) a)*(πᵣ) (universalRegularHaarComparison α μ f)) *
      (j) R * ((j) ((π₀) a)*(πᵣ) (universalRegularHaarComparison α μ f))) := by
  let z := star ((π₀) a)*R*((π₀) a)
  let y := (πᵣ) (universalRegularHaarComparison α μ f)
  let K := (i) (z-z⁺)
  have hz : IsSelfAdjoint z := by
    show star z=z
    simp only [z,star_mul,star_star,hR.star_eq,mul_assoc]
  have hK : K.val ∈ (E).hilbert.compactOperators := c.compact_sub_positivePart z hz (hPos a)
  have hOrbit : Continuous fun g : G => (E).translate g K :=
    (E).normContinuousEndomorphism_continuous (z-z⁺)
  have hComp : (((j) (z-z⁺))*y).val ∈ (M).compactOperators := by
    have h := c.haarCanonicalDescended_locallyCompact μ hF K hOrbit
      (fun a => (E).hilbert.mul_adjointable_mem_compact (c.toKasparovCycle.leftAdjointableCoefficient a) hK) f
    change ((E).haarCanonicalDescendedAdjointable μ K hOrbit).val * y.val ∈ (M).compactOperators at h
    have he : (j) (z-z⁺) = (E).haarCanonicalDescendedAdjointable μ K hOrbit :=
      (E).haarCanonicalAdjointableDescentHom_apply μ K hOrbit
    simpa only [he] using h
  have hq : (qᵣ) (((j) (z-z⁺))*y)=0 :=
    (Qᵣ).quotientStarHom_eq_zero.mpr (((M).mem_compactIdeal _).mpr hComp)
  have he : (qᵣ) ((j) z*y)=(qᵣ) ((j) z⁺*y) := by
    apply sub_eq_zero.mp
    simpa only [map_sub,sub_mul] using hq
  have hPos' : 0 ≤ (j) z⁺ := by
    obtain ⟨w,hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (CFC.posPart_nonneg z)
    rw [hw,map_mul,map_star]
    exact star_mul_self_nonneg _
  calc
    _ = (qᵣ) (star y*((j) z*y)) := by
      congr 1
      simp only [z,map_mul,map_star,star_mul,mul_assoc]
    _ = (qᵣ) (star y*((j) z⁺*y)) := by rw [map_mul,he,← map_mul]
    _ ≥ 0 := (Qᵣ).quotientStarHom_nonneg (by
      rw [← mul_assoc]
      exact star_left_conjugate_nonneg hPos' y)

theorem haarReduced_localizedPositive (R : D) (hR : IsSelfAdjoint R)
    (hPos : ∀ a : A, 0 ≤ (q) ((i) (star ((π₀) a)*R*((π₀) a)))) (b : Aᵣ) :
    0 ≤ (qᵣ) (star ((πᵣ) b)*(j) R*((πᵣ) b)) := by
  let Φ (T : (M).adjointable) := (qᵣ) (star T*(j) R*T)
  have hΦ : Continuous Φ := (Qᵣ).quotientStarHom_continuous.comp
    ((continuous_star.mul continuous_const).mul continuous_id)
  change 0 ≤ Φ ((πᵣ) b)
  refine (denseRange_universalRegularHaarComparison α μ).induction_on b
    (isClosed_le continuous_const (hΦ.comp (c.reducedLeftRepresentation_continuous μ hF))) ?_
  intro f
  let y := (πᵣ) (universalRegularHaarComparison α μ f)
  have hT : Tendsto (fun a : A => (j) ((π₀) a)*y) (CStarAlgebra.approximateUnit A) (nhds y) := by
    apply tendsto_subtype_rng.mpr
    exact c.tendsto_haarCanonicalLeftMultiplier_mul_representation μ hF f
  exact (isClosed_le continuous_const continuous_id).mem_of_tendsto
    (hΦ.continuousAt.tendsto.comp hT) (Eventually.of_forall (c.reducedTruncatedPositivity μ hF R hR hPos f))

end Bost.Analytic.ContinuousKasparovCycle
