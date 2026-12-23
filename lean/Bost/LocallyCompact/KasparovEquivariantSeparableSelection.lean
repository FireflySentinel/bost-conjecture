module

public import Bost.LocallyCompact.KasparovEquivariantSelection

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β)
    [E.StronglyContinuous] (μ : Measure G) [IsHaarMeasure μ]

local notation "M" => E.hilbert
local notation "D" => E.hilbert.adjointable
local notation "J" => E.hilbert.compactIdeal
local instance separableSelectionOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance separableSelectionStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _


private theorem exists_dense_sequence_in_separable_set {X : Type*} [PseudoMetricSpace X]
    (S : Set X) (hS : IsSeparable S) (hn : S.Nonempty) :
    ∃ u : ℕ → X, (∀ n, u n ∈ S) ∧ S ⊆ closure (Set.range u) := by
  let : SeparableSpace S := hS.separableSpace
  let : Nonempty S := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  let u := denseSeq S
  exact ⟨fun n => (u n).val,fun n => (u n).property,fun x hx => by
    have h := mem_closure_image (continuous_subtype_val (p := (· ∈ S))).continuousAt (denseRange_denseSeq S ⟨x,hx⟩)
    simpa only [← Set.range_comp,Function.comp_def] using h⟩

include μ in
theorem exists_haarTechnicalPartitionOn [SeparableSpace (M).V] {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (ξ : IsometricAction ℂ G R) [ξ.PreservesStar] [ξ.StronglyContinuous] (φ : R →⋆ₐ[ℂ] D)
    (hφ : ∀ g x, φ (ξ g x)=E.translate g (φ x)) (I : OAI.Pureness.ClosedStarIdeal R)
    (hI : ∀ g x, x ∈ I.ideal → ξ g x ∈ I.ideal) (F T : Set R) (S : Set D)
    (hF : IsSeparable F) (hT : IsSeparable T) (hS : IsSeparable S)
    (hFn : F.Nonempty) (hTn : T.Nonempty) (hSn : S.Nonempty)
    (hA : ∀ x ∈ F, x ∈ I.ideal) (hB : ∀ x ∈ I.ideal, ∀ z ∈ S, φ x*z ∈ J)
    (hBC : ∀ z ∈ S, z ∈ E.normContinuousEndomorphisms) :
    ∃ m k : D, 0 ≤ m ∧ 0 ≤ k ∧ m+k=1 ∧ Continuous (fun g : G => E.translate g m) ∧
      Continuous (fun g : G => E.translate g k) ∧
      (∀ g, E.translate g m-m ∈ J ∧ E.translate g k-k ∈ J) ∧
      (∀ x ∈ F, k*φ x ∈ J) ∧ (∀ x ∈ S, m*x ∈ J) ∧ (∀ x ∈ T, m*φ x-φ x*m ∈ J) := by
  obtain ⟨a,ha,ha'⟩ := exists_dense_sequence_in_separable_set F hF hFn
  obtain ⟨b,hb,hb'⟩ := exists_dense_sequence_in_separable_set S hS hSn
  obtain ⟨c,hc,hc'⟩ := exists_dense_sequence_in_separable_set T hT hTn
  obtain ⟨m,k,hm,hk,hOne,hmC,hkC,hEq,hA₀,hB₀,hC₀⟩ := E.exists_haarTechnicalPartition μ ξ φ hφ I hI a c b
    (fun n => hA _ (ha n)) (fun x hx n => hB x hx _ (hb n)) (fun n => hBC _ (hb n))
  have hJ := (M).compactClosedStarIdeal.isClosed
  have hf : Continuous φ := (φ.toAlgHom.toLinearMap.mkContinuous 1 (fun x =>
    (NonUnitalStarAlgHom.norm_apply_le φ x).trans_eq (one_mul _).symm)).continuous
  refine ⟨m,k,hm,hk,hOne,hmC,hkC,hEq,?_,?_,?_⟩
  · intro x hx
    exact closure_minimal (by rintro _ ⟨i,rfl⟩; exact hA₀ i) (hJ.preimage (continuous_const.mul hf)) (ha' hx)
  · intro x hx
    exact closure_minimal (by rintro _ ⟨i,rfl⟩; exact hB₀ i) (hJ.preimage (continuous_const.mul continuous_id)) (hb' hx)
  · intro x hx
    exact closure_minimal (by rintro _ ⟨i,rfl⟩; exact hC₀ i)
      (hJ.preimage ((continuous_const.mul hf).sub (hf.mul continuous_const))) (hc' hx)

end Bost.Analytic.EquivariantHilbertModule
