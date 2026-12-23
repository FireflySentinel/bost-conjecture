module

public import Bost.LocallyCompact.KasparovFiberCoefficientSpan
public import Bost.LocallyCompact.KasparovGeneratingSet
public import Bost.LocallyCompact.KasparovHomotopyClasses

@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Analytic

open Statement LocallyCompact


variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*}
  [Group G] [TopologicalSpace G] [SecondCountableTopology G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}


namespace ContinuousKasparovHomotopy

open ContinuousKasparovCycle

variable {c d : ContinuousKasparovCycle α β} (P : ContinuousKasparovHomotopy c d)
  (F : GeneratingSet c) (F' : GeneratingSet d) (L : GeneratingSet P.pathCycle)

omit [SecondCountableTopology G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace B] in
theorem exists_restrictionData_with_endpointSpans :
    ∃ S : Set B, IsSeparable S ∧
      ∀ D : NonUnitalStarSubalgebra 𝕜 B, S ⊆ (D : Set B) →
      ∀ (r : F.Restriction D) (r' : F'.Restriction D),
      L.values ⊆ (coefficientPaths (J := I) D : Set C(I,B)) ∧
      ∀ p : L.Restriction (coefficientPaths (J := I) D),
        closure (P.start.map '' (p.data.V : Set P.pathCycle.E.hilbert.V)) =
          (r.data.V : Set c.E.hilbert.V) ∧
        closure (P.finish.map '' (p.data.V : Set P.pathCycle.E.hilbert.V)) =
          (r'.data.V : Set d.E.hilbert.V) := by
  obtain ⟨S₀,hS₀,h₀⟩ := P.start.exists_countable_coefficients_for_equal_endpointSpans
    L.countable F.countable L.dense F.dense
  obtain ⟨S₁,hS₁,h₁⟩ := P.finish.exists_countable_coefficients_for_equal_endpointSpans
    L.countable F'.countable L.dense F'.dense
  let H := ⋃ f : L.values, range f.val
  have hH : IsSeparable H := by
    have := L.countable_values.to_subtype
    exact IsSeparable.iUnion fun f => isSeparable_range f.val.continuous
  refine ⟨(S₀ ∪ S₁) ∪ H, (hS₀.union hS₁).isSeparable.union hH,fun D hD r r' => ⟨?_,?_⟩⟩
  · intro f hf t
    exact hD (Or.inr (mem_iUnion.mpr ⟨⟨f,hf⟩, mem_range_self t⟩))
  · intro p
    rw [p.span_eq, r.span_eq, r'.span_eq, P.start.closure_image_closedCoefficientSpan,
      P.finish.closure_image_closedCoefficientSpan, h₀ D (subset_union_left.trans (subset_union_left.trans hD)),
      h₁ D (subset_union_right.trans (subset_union_left.trans hD))]
    exact ⟨rfl,rfl⟩

end ContinuousKasparovHomotopy

end Bost.Analytic
