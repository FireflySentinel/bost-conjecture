module

public import Bost.LocallyCompact.KasparovPathCoefficientStage
public import Bost.Analytic.KasparovHomotopy
public import Bost.Analytic.CountableCoefficientApproximation

@[expose] public section

noncomputable section
open Set Topology Bost.LocallyCompact
open scoped unitInterval

namespace Bost.Analytic.KasparovFiberEvaluation

variable {𝕜 : Type} {G A B : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [ContinuousStar B] {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  {P : KasparovCycle α (sectionAction (J := I) β)} {t : I} {c : KasparovCycle α β}
  (e : KasparovFiberEvaluation P t c)

omit [CStarRing A] in
theorem closure_image_closedCoefficientSpan (D : NonUnitalStarSubalgebra 𝕜 B)
    (W : Set P.E.hilbert.V) :
    closure (e.map '' (P.E.hilbert.closedVectorSpan
      (P.E.hilbert.coefficientVectors (coefficientPaths (J := I) D) W) : Set P.E.hilbert.V)) =
      (c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D (e.map '' W)) : Set c.E.hilbert.V) := by
  let S := P.E.hilbert.coefficientVectors (coefficientPaths (J := I) D) W
  let T := c.E.hilbert.coefficientVectors D (e.map '' W)
  let V := P.E.hilbert.closedVectorSpan S
  let U := c.E.hilbert.closedVectorSpan T
  change closure (e.map '' (V : Set P.E.hilbert.V)) = (U : Set c.E.hilbert.V)
  have hF : S ⊆ (U.comap e.map.toLinearMap : Set P.E.hilbert.V) := by
    intro x hx
    change e.map x ∈ U
    apply c.E.hilbert.subset_closedVectorSpan T
    rcases hx with hx | ⟨⟨w, f⟩, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · rw [e.right]
      exact Or.inr ⟨(⟨e.map w.val, ⟨w.val, w.property, rfl⟩⟩, ⟨f.val t, f.property t⟩), rfl⟩
  have hV : (V : Set P.E.hilbert.V) ⊆ (U.comap e.map.toLinearMap : Set P.E.hilbert.V) :=
    closure_minimal (Submodule.span_le.mpr hF) ((Submodule.isClosed_topologicalClosure _).preimage e.map.continuous)
  have hU : T ⊆ (V.map e.map.toLinearMap : Set c.E.hilbert.V) := by
    intro y hy
    rcases hy with ⟨w, hw, rfl⟩ | ⟨⟨z, b⟩, rfl⟩
    · exact ⟨w, P.E.hilbert.subset_closedVectorSpan S (Or.inl hw), rfl⟩
    · obtain ⟨w, hw, hz⟩ := z.property
      let f : coefficientPaths (J := I) D := ⟨ContinuousMap.const I b.val, fun _ => b.property⟩
      refine ⟨P.E.hilbert.right f.val w, P.E.hilbert.subset_closedVectorSpan S
        (Or.inr ⟨(⟨w, hw⟩, f), rfl⟩), ?_⟩
      change e.map (P.E.hilbert.right f.val w) = c.E.hilbert.right b.val z.val
      exact (e.right w f.val).trans (congrArg (c.E.hilbert.right b.val) hz)
  apply le_antisymm
  · exact closure_minimal (image_subset_iff.mpr hV) (Submodule.isClosed_topologicalClosure _)
  · change (U : Set c.E.hilbert.V) ⊆ closure (V.map e.map.toLinearMap : Set c.E.hilbert.V)
    exact closure_mono (Submodule.span_le.mpr hU)

omit [CStarRing A] in
theorem dense_rightSpan_image {W : Set P.E.hilbert.V}
    (hW : Dense (Submodule.span 𝕜
      (range fun p : W × C(I, B) => P.E.hilbert.right p.2 p.1.val) : Set P.E.hilbert.V)) :
    Dense (Submodule.span 𝕜 (range fun p : (e.map '' W) × B => c.E.hilbert.right p.2 p.1.val) :
      Set c.E.hilbert.V) := by
  let V := Submodule.span 𝕜 (range fun p : W × C(I, B) => P.E.hilbert.right p.2 p.1.val)
  let U := Submodule.span 𝕜 (range fun p : (e.map '' W) × B => c.E.hilbert.right p.2 p.1.val)
  change Dense (U : Set c.E.hilbert.V)
  have hVU : V ≤ U.comap e.map.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨w, f⟩, rfl⟩
    change e.map (P.E.hilbert.right f w.val) ∈ U
    rw [e.right]
    exact Submodule.subset_span ⟨(⟨e.map w.val, ⟨w.val, w.property, rfl⟩⟩, f t), rfl⟩
  have hRange : range e.map ⊆ closure (U : Set c.E.hilbert.V) := by
    rintro _ ⟨x, rfl⟩
    have h : (V : Set P.E.hilbert.V) ⊆ e.map ⁻¹' closure (U : Set c.E.hilbert.V) :=
      fun _ hx => subset_closure (hVU hx)
    exact closure_minimal h (isClosed_closure.preimage e.map.continuous) (hW x)
  exact fun x => closure_minimal hRange isClosed_closure (e.dense x)

omit [CStarRing A] in
theorem exists_countable_coefficients_for_equal_endpointSpans
    {W : Set P.E.hilbert.V} {Z : Set c.E.hilbert.V} (hW : W.Countable) (hZ : Z.Countable)
    (hw : Dense (Submodule.span 𝕜 (range fun p : W × C(I, B) => P.E.hilbert.right p.2 p.1.val) :
      Set P.E.hilbert.V))
    (hz : Dense (Submodule.span 𝕜 (range fun p : Z × B => c.E.hilbert.right p.2 p.1.val) : Set c.E.hilbert.V)) :
    ∃ S : Set B, S.Countable ∧ ∀ (D : NonUnitalStarSubalgebra 𝕜 B), S ⊆ (D : Set B) →
      c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D (e.map '' W)) =
        c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D Z) := by
  let : Countable W := hW.to_subtype
  let : Countable Z := hZ.to_subtype
  obtain ⟨S₁, hS₁, h₁⟩ := c.E.hilbert.exists_countable_coefficients_for_span
    (fun w : W => e.map w.val) Z (fun w => hz (e.map w.val))
  obtain ⟨S₂, hS₂, h₂⟩ := c.E.hilbert.exists_countable_coefficients_for_span
    (fun z : Z => z.val) (e.map '' W) (fun z => e.dense_rightSpan_image hw z.val)
  refine ⟨S₁ ∪ S₂, hS₁.union hS₂, fun D hD => ?_⟩
  have hle {X Y : Set c.E.hilbert.V}
      (h : X ⊆ c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D Y)) :
      c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D X) ≤
        c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D Y) := by
    apply closure_minimal _ (Submodule.isClosed_topologicalClosure _)
    apply Submodule.span_le.mpr
    intro x hx
    rcases hx with hx | ⟨⟨y, b⟩, rfl⟩
    · exact h hx
    · exact c.E.hilbert.right_closedCoefficientSpan D Y b (h y.property)
  exact le_antisymm (hle (by rintro _ ⟨w, hw', rfl⟩; exact h₁ D (subset_union_left.trans hD) ⟨w, hw'⟩))
    (hle fun z hz' => h₂ D (subset_union_right.trans hD) ⟨z, hz'⟩)

def restrictToFiberSubmodule (V : Submodule 𝕜 P.E.hilbert.V) (U : Submodule 𝕜 c.E.hilbert.V)
    (hU : closure (e.map '' (V : Set P.E.hilbert.V)) = (U : Set c.E.hilbert.V)) : V →L[𝕜] U :=
  (e.map.comp V.subtypeL).codRestrict U (fun x =>
    show e.map x.val ∈ (U : Set c.E.hilbert.V) from
      hU ▸ (show e.map x.val ∈ closure (e.map '' (V : Set P.E.hilbert.V)) from
        subset_closure ⟨x.val, x.property, rfl⟩))

omit [CStarRing A] in
theorem denseRange_restrictToFiberSubmodule (V : Submodule 𝕜 P.E.hilbert.V) (U : Submodule 𝕜 c.E.hilbert.V)
    (hU : closure (e.map '' (V : Set P.E.hilbert.V)) = (U : Set c.E.hilbert.V)) :
    DenseRange (e.restrictToFiberSubmodule V U hU) := by
  have he : Subtype.val '' range (e.restrictToFiberSubmodule V U hU) = e.map '' (V : Set P.E.hilbert.V) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.restrictToFiberSubmodule V U hU ⟨x, hx⟩, mem_range_self _, rfl⟩
  intro y
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, he, hU]
  exact y.property

omit [CStarRing A] in
theorem restrictToFiberSubmodule_inner (V : Submodule 𝕜 P.E.hilbert.V) (U : Submodule 𝕜 c.E.hilbert.V)
    (hU : closure (e.map '' (V : Set P.E.hilbert.V)) = (U : Set c.E.hilbert.V)) (x y : V) :
    c.E.hilbert.inner (e.restrictToFiberSubmodule V U hU x).val (e.restrictToFiberSubmodule V U hU y).val =
      P.E.hilbert.inner x.val y.val t :=
  e.inner x.val y.val

end Bost.Analytic.KasparovFiberEvaluation
