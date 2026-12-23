module

public import Bost.LocallyCompact.KasparovSeparableCycle
public import Bost.Analytic.CountableCoefficientApproximation
public import Bost.KK.Descent.Amplify
public import Bost.KK.Existence.Separable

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

local instance subCStarPush {R : Type*} [NonUnitalNormedRing R] [NormedSpace 𝕜 R] [StarRing R]
    [CStarRing R] (D : NonUnitalStarSubalgebra 𝕜 R) : CStarRing D where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

namespace SeparablePush

variable {C : Type*} [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C]
  [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
  [SeparableSpace C] {γ : IsometricAction 𝕜 G C} {c : ContinuousKasparovCycle α β}
  {y : ContinuousKasparovCycle α γ} {ι : C →⋆ₙₐ[𝕜] B}
  (H : KasparovCycle.PushWitness y.toKasparovCycle ι c.toKasparovCycle)
  (hC : IsCStar 𝕜 C) (hι : Continuous ι)


def sourceVectors : Set c.E.hilbert.V :=
  range (fun p : y.E.hilbert.V × C => H.T p.1 (ι p.2))

omit [SecondCountableTopology G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
include hι in
theorem sourceVectors_separable : IsSeparable (sourceVectors H) := by
  have := y.E.hilbert.separableSpace_of_generalCountablyGenerated y.countablyGenerated
  exact isSeparable_range ((H.T.continuous.comp continuous_fst).clm_apply (hι.comp continuous_snd))

omit [SecondCountableTopology G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace B] [SeparableSpace C] in
include hC in
theorem right_span (V : Submodule 𝕜 c.E.hilbert.V) (hV : IsClosed (V : Set c.E.hilbert.V)) (b : B)
    (hb : ∀ x ∈ sourceVectors H, c.E.hilbert.right b x ∈ V) (x : y.E.hilbert.V) : H.T x b ∈ V := by
  have h : range (fun d => y.E.hilbert.right d x) ⊆ (H.T.flip b) ⁻¹' (V : Set c.E.hilbert.V) := by
    rintro _ ⟨d,rfl⟩
    change H.T (y.E.hilbert.right d x) b ∈ V
    rw [KK.Amplify.T_balanced H.inner H.dense, H.right]
    exact hb _ ⟨(x,d),rfl⟩
  exact closure_minimal h (hV.preimage (H.T.flip b).continuous) (y.E.hilbert.right_closure hC x)

omit [SecondCountableTopology G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace B] [SeparableSpace C] in
include hC in
theorem dense_sourceVectors :
    Dense (Submodule.span 𝕜 (range fun p : sourceVectors H × B => c.E.hilbert.right p.2 p.1.val) :
      Set c.E.hilbert.V) := by
  let V := Submodule.span 𝕜 (range fun p : sourceVectors H × B => c.E.hilbert.right p.2 p.1.val)
  have h : (Submodule.span 𝕜 (range fun p : y.E.hilbert.V × B => H.T p.1 p.2)) ≤
      V.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,b⟩,rfl⟩
    exact right_span H hC _ (Submodule.isClosed_topologicalClosure V) b
      (fun z hz => V.le_topologicalClosure (Submodule.subset_span ⟨(⟨z,hz⟩,b),rfl⟩)) x
  exact fun x => closure_minimal (fun _ hz => h hz) (Submodule.isClosed_topologicalClosure V) (H.dense x)

variable {W : Set c.E.hilbert.V} (hW : W.Countable)
    (hd : Dense (Submodule.span 𝕜 (range fun p : W × B => c.E.hilbert.right p.2 p.1.val) : Set c.E.hilbert.V))

def targetSpan (D : NonUnitalStarSubalgebra 𝕜 B) : Submodule 𝕜 c.E.hilbert.V :=
  (Submodule.span 𝕜 (range fun p : y.E.hilbert.V × D => H.T p.1 p.2.val)).topologicalClosure

omit [SecondCountableTopology G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] in
theorem right_targetSpan (D : NonUnitalStarSubalgebra 𝕜 B) (b : D) :
    MapsTo (c.E.hilbert.right b.val) (targetSpan H D : Set c.E.hilbert.V) (targetSpan H D : Set c.E.hilbert.V) := by
  apply c.E.hilbert.mapsTo_closedVectorSpan
  rintro _ ⟨⟨x,d⟩,rfl⟩
  apply c.E.hilbert.subset_closedVectorSpan
  exact ⟨(x,d*b),(H.right x d.val b.val)⟩

omit [SecondCountableTopology G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace B] in
include hC hι hW hd in
theorem exists_span_eq :
    ∃ S : Set B, IsSeparable S ∧ range ι ⊆ S ∧
      ∀ D : NonUnitalStarSubalgebra 𝕜 B, S ⊆ (D : Set B) →
        c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D W) = targetSpan H D := by
  have := hW.to_subtype
  obtain ⟨Z,hZ,hZd⟩ := sourceVectors_separable H hι
  have := hZ.to_subtype
  obtain ⟨S₁,h₁,p₁⟩ := c.E.hilbert.exists_countable_coefficients_for_span (fun z : Z => z.val) W
    (fun z => hd z.val)
  obtain ⟨S₂,h₂,p₂⟩ := c.E.hilbert.exists_countable_coefficients_for_span (fun w : W => w.val)
    (sourceVectors H) (fun w => dense_sourceVectors H hC w.val)
  refine ⟨range ι ∪ (S₁ ∪ S₂),(isSeparable_range hι).union (h₁.union h₂).isSeparable,
    subset_union_left,fun D hD => ?_⟩
  let V := c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D W)
  have hr : range ι ⊆ (D : Set B) := subset_union_left.trans hD
  have hvs : sourceVectors H ⊆ (V : Set c.E.hilbert.V) :=
    hZd.trans (closure_minimal
      (fun z hz => p₁ D (subset_union_left.trans (subset_union_right.trans hD)) ⟨z,hz⟩)
        (Submodule.isClosed_topologicalClosure _))
  have hst : sourceVectors H ⊆ (targetSpan H D : Set c.E.hilbert.V) := by
    rintro _ ⟨⟨x,b⟩,rfl⟩
    exact c.E.hilbert.subset_closedVectorSpan _ ⟨(x,⟨ι b,hr (mem_range_self b)⟩),rfl⟩
  have hle {L : Set c.E.hilbert.V} (hL : L ⊆ (targetSpan H D : Set c.E.hilbert.V)) :
      c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D L) ≤ targetSpan H D := by
    apply closure_minimal _ (Submodule.isClosed_topologicalClosure _)
    apply Submodule.span_le.mpr
    rintro x (hx|⟨⟨y,b⟩,rfl⟩)
    · exact hL hx
    · exact right_targetSpan H D b (hL y.property)
  refine le_antisymm (hle (fun w hw =>
    hle hst (p₂ D (subset_union_right.trans (subset_union_right.trans hD)) ⟨w,hw⟩))) ?_
  apply closure_minimal _ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,b⟩,rfl⟩
  exact right_span H hC V (Submodule.isClosed_topologicalClosure _) b.val
    (fun z hz => c.E.hilbert.right_closedCoefficientSpan D W b (hvs hz)) x

variable {D : NonUnitalStarSubalgebra 𝕜 B}
  {δ : IsometricAction 𝕜 G D} [δ.StronglyContinuous]
  (hδ : ∀ g b, (δ g b).val = β g b.val)
  (r : c.toKasparovCycle.RestrictionData D) (hr : r.hilbert.CountablyGenerated)
  (hV : r.V = targetSpan H D)

def liftHom (ι : C →⋆ₙₐ[𝕜] B) (hi : range ι ⊆ (D : Set B)) : C →⋆ₙₐ[𝕜] D where
  toFun b := ⟨ι b,hi (mem_range_self b)⟩
  map_zero' := Subtype.ext (map_zero ι)
  map_add' b b' := Subtype.ext (map_add ι b b')
  map_smul' s b := Subtype.ext (map_smul ι s b)
  map_mul' b b' := Subtype.ext (map_mul ι b b')
  map_star' b := Subtype.ext (map_star ι b)

def restrictBilinear {E F L R : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    [NormedAddCommGroup R] [NormedSpace 𝕜 R]
    (T : E →L[𝕜] F →L[𝕜] L) (V : Submodule 𝕜 L) (i : R →L[𝕜] F) (hm : ∀ x d, T x (i d) ∈ V) :
    E →L[𝕜] R →L[𝕜] V := by
  let U : E →L[𝕜] R →L[𝕜] L := (T.flip.comp i).flip
  let F' : E →ₗ[𝕜] (R →L[𝕜] V) :=
    { toFun := fun x => (U x).codRestrict V (hm x)
      map_add' := fun x y => ContinuousLinearMap.ext fun d => Subtype.ext (map_add (U.flip d) x y)
      map_smul' := fun a x => ContinuousLinearMap.ext fun d => Subtype.ext (map_smul (U.flip d) a x) }
  exact F'.mkContinuous ‖U‖ fun x =>
    ContinuousLinearMap.opNorm_le_bound (F' x) (mul_nonneg (norm_nonneg U) (norm_nonneg x))
      (fun d => (U x).le_of_opNorm_le (U.le_opNorm x) d)

def creation (hV : r.V = targetSpan H D) : y.E.hilbert.V →L[𝕜] D →L[𝕜] r.V :=
  restrictBilinear (R := D) H.T r.V D.toNonUnitalSubalgebra.toSubmodule.subtypeL (fun x d => by
    rw [hV]
    exact c.E.hilbert.subset_closedVectorSpan _ ⟨(x,d),rfl⟩)

omit [SecondCountableTopology G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] in
theorem dense_creation (hV : r.V = targetSpan H D) :
    Dense (Submodule.span 𝕜 (range fun p : y.E.hilbert.V × D =>
      creation H r hV p.1 p.2) : Set r.V) := by
  let S := range fun p : y.E.hilbert.V × D => creation H r hV p.1 p.2
  have hi : Subtype.val '' (Submodule.span 𝕜 S : Set r.V) =
      (Submodule.span 𝕜 (range fun p : y.E.hilbert.V × D => H.T p.1 p.2.val) : Set c.E.hilbert.V) := by
    change ((Submodule.span 𝕜 S).map r.V.subtype : Set c.E.hilbert.V) = _
    rw [Submodule.map_span]
    unfold S
    rw [← range_comp]
    rfl
  intro x
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,hi]
  change x.val ∈ targetSpan H D
  rw [← hV]
  exact x.property

def witness (hV : r.V = targetSpan H D) (hi : range ι ⊆ (D : Set B)) :
    KasparovCycle.PushWitness y.toKasparovCycle (liftHom ι hi)
      (c.restrictCycle r hδ hr).toKasparovCycle where
  T := creation H r hV
  inner x y a b := Subtype.ext (H.inner x y a.val b.val)
  right x a b := Subtype.ext (H.right x a.val b.val)
  dense := dense_creation H r hV
  rep a x b := Subtype.ext (H.rep a x b.val)
  grading x b := Subtype.ext (H.grading x b.val)
  act g x b := by
    apply Subtype.ext
    change c.E.act g (H.T x b.val) = H.T (y.E.act g x) (δ g b).val
    rw [hδ,H.act]
  operator x b := Subtype.ext (H.operator x b.val)

end SeparablePush

end Bost.Analytic
