module

public import Bost.LocallyCompact.HaarMonotoneQuasicentral
public import Bost.LocallyCompact.NormContinuousEndomorphisms
public import Bost.Analytic.KasparovCompactIdeal
public import Bost.Analytic.KasparovProductCalkin

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped CStarAlgebra

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β)
    [E.StronglyContinuous] (μ : Measure G) [IsHaarMeasure μ]

local notation "M" => E.hilbert
local notation "D" => E.hilbert.adjointable
local notation "R" => E.NormContinuousEndomorphismAlgebra
local notation "ι" => E.normContinuousEndomorphismsInclusion
local notation "γ" => E.normContinuousEndomorphismAction

local instance compactStageOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance compactStageStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _
local instance compactStageOrderNC : PartialOrder R := CStarAlgebra.spectralOrder _
local instance compactStageStarOrderNC : StarOrderedRing R := CStarAlgebra.spectralOrderedRing _


def normContinuousCompactIdeal : OAI.Pureness.ClosedStarIdeal R where
  ideal := (M).compactIdeal.comap (ι).toRingHom
  isClosed := (M).compactClosedStarIdeal.isClosed.preimage continuous_subtype_val
  star_mem hx := (M).compactClosedStarIdeal.star_mem hx

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [E.StronglyContinuous] in
private theorem normContinuousCompactIdeal_invariant (g : G) (a : R)
    (ha : a ∈ E.normContinuousCompactIdeal.ideal) : (γ) g a ∈ E.normContinuousCompactIdeal.ideal := by
  change (ι) a ∈ (M).compactIdeal at ha
  change E.translate g ((ι) a) ∈ (M).compactIdeal
  exact ((M).mem_compactIdeal _).mpr (E.translate_mem_compact g (((M).mem_compactIdeal _).mp ha))

include μ in
omit [T2Space G] in
theorem exists_monotoneHaarCompactSequence (K : ℕ → Set G) (hK : ∀ n, IsCompact (K n))
    (F W : ℕ → Finset D) (δ ε : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hε : ∀ n, 0 < ε n)
    (hF : ∀ n x, x ∈ F n → x ∈ E.normContinuousEndomorphisms)
    (hW : ∀ n x, x ∈ W n → x.val ∈ (M).compactOperators) :
    ∃ u : ℕ → D, u 0=0 ∧ Monotone u ∧ (∀ n, (u n).val ∈ (M).compactOperators ∧ 0 ≤ u n ∧ u n ≤ 1) ∧
      (∀ n x, x ∈ W n → ‖x-u (n+1)*x‖ ≤ δ n) ∧
      (∀ n x, x ∈ F n → ‖x*u (n+1)-u (n+1)*x‖ < δ n) ∧
      ∀ n g, g ∈ K n → ‖E.translate g (u (n+1))-u (n+1)‖ < ε n := by
  classical
  let F₀ (n : ℕ) := (F n).attach.image fun x => E.mkNormContinuousEndomorphism x.val (hF n x.val x.property)
  let W₀ (n : ℕ) := (W n).attach.image fun x => E.mkNormContinuousEndomorphism x.val
    (E.mem_normContinuousEndomorphisms_of_compact (hW n x.val x.property))
  let τ (n : ℕ) := min (δ n) (ε n)
  have hτ (n : ℕ) : 0 < τ n := lt_min (hδ n) (hε n)
  have hW₀ (n : ℕ) (x : R) (hx : x ∈ W₀ n) : x ∈ E.normContinuousCompactIdeal.ideal := by
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact ((M).mem_compactIdeal y.val).mpr (hW n y.val y.property)
  obtain ⟨v,hz,hMono,hv,hα,hC,hA⟩ := Bost.LocallyCompact.exists_haarMonotoneQuasicentralSequence (γ) μ
    E.normContinuousCompactIdeal E.normContinuousCompactIdeal_invariant K hK F₀ W₀ hW₀ τ hτ
  let u (n : ℕ) := (ι) (v n)
  have hle {x y : R} (h : x ≤ y) : (ι) x ≤ (ι) y := sub_nonneg.mp (by
    simpa only [map_sub] using starAlgHom_preserves_nonneg (ι) (sub_nonneg.mpr h))
  refine ⟨u,by rw [show u 0=(ι) (v 0) from rfl,hz,map_zero],fun _ _ h => hle (hMono h),
    fun n => ⟨((M).mem_compactIdeal _).mp (hv n).1,starAlgHom_preserves_nonneg (ι) (hv n).2.1,?_
      ⟩,?_,?_,?_⟩
  · simpa only [map_one] using hle (hv n).2.2
  · intro n x hx
    let b := E.mkNormContinuousEndomorphism x (E.mem_normContinuousEndomorphisms_of_compact (hW n x hx))
    have hb : b ∈ W₀ n := Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩
    have h : ‖(ι) (b-v (n+1)*b)‖ < τ n := hA n b hb
    rw [map_sub,map_mul] at h
    exact h.le.trans (min_le_left _ _)
  · intro n x hx
    let b := E.mkNormContinuousEndomorphism x (hF n x hx)
    have hb : b ∈ F₀ n := Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩
    have h : ‖(ι) (b*v (n+1)-v (n+1)*b)‖ < τ n := hC n b hb
    rw [map_sub,map_mul,map_mul] at h
    exact h.trans_le (min_le_left _ _)
  · intro n g hg
    have h : ‖(ι) ((γ) g (v (n+1))-v (n+1))‖ < τ n := hα n g hg
    rw [map_sub] at h
    exact h.trans_le (min_le_right _ _)

end Bost.Analytic.EquivariantHilbertModule
