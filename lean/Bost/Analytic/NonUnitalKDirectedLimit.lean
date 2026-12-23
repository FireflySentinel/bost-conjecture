module

public import Bost.Analytic.NonUnitalFiniteCornerK

@[expose] public section

noncomputable section
open Set Topology
open scoped Classical

namespace Bost.Analytic

variable (𝕜 : Type) [RCLike 𝕜] (X : Type*) [SemilatticeSup X] [OrderBot X]
    (A : Type*) [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (E : X → Type*) [∀ x, NonUnitalNormedRing (E x)] [∀ x, NormedSpace 𝕜 (E x)]
    [∀ x, IsScalarTower 𝕜 (E x) (E x)] [∀ x, SMulCommClass 𝕜 (E x) (E x)]

structure NonUnitalKExhaustion where
  embed : ∀ i, E i →ₙₐ[𝕜] A
  isEmbedding : ∀ i, IsEmbedding (embed i)
  range_mono : Monotone fun i => (embed i).range
  isClosed_range : ∀ i, IsClosed ((embed i).range : Set A)
  dense_iUnion : Dense (⋃ i, ((embed i).range : Set A))

namespace NonUnitalKExhaustion

variable {𝕜 X A E} (D : NonUnitalKExhaustion 𝕜 X A E)

def transition {i k : X} (h : i ≤ k) : E i →ₙₐ[𝕜] E k :=
  factorThroughRange (D.embed i) (D.embed k) (D.isEmbedding k).injective (D.range_mono h)

omit [OrderBot X] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [∀ (x : X), IsScalarTower 𝕜 (E x) (E x)] [∀ (x : X), SMulCommClass 𝕜 (E x) (E x)] in
theorem embed_comp_transition {i k : X} (h : i ≤ k) :
    (D.embed k).comp (D.transition h) = D.embed i :=
  comp_factorThroughRange _ _ _ _

omit [OrderBot X] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [∀ (x : X), IsScalarTower 𝕜 (E x) (E x)] [∀ (x : X), SMulCommClass 𝕜 (E x) (E x)] in
theorem continuous_transition {i k : X} (h : i ≤ k) : Continuous (D.transition h) :=
  continuous_factorThroughRange _ _ (D.isEmbedding i).continuous (D.isEmbedding k) (D.range_mono h)

omit [OrderBot X] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [∀ (x : X), IsScalarTower 𝕜 (E x) (E x)] [∀ (x : X), SMulCommClass 𝕜 (E x) (E x)] in
theorem transition_self (i : X) : D.transition (le_rfl : i ≤ i) = NonUnitalAlgHom.id 𝕜 (E i) := by
  apply NonUnitalAlgHom.ext
  intro x
  exact (D.isEmbedding i).injective (DFunLike.congr_fun (D.embed_comp_transition (le_rfl : i ≤ i)) x)

omit [OrderBot X] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [∀ (x : X), IsScalarTower 𝕜 (E x) (E x)] [∀ (x : X), SMulCommClass 𝕜 (E x) (E x)] in
theorem transition_comp {i j k : X} (h : i ≤ j) (h' : j ≤ k) :
    (D.transition h').comp (D.transition h) = D.transition (h.trans h') := by
  apply NonUnitalAlgHom.ext
  intro x
  apply (D.isEmbedding k).injective
  change (D.embed k).comp (D.transition h') (D.transition h x) =
    (D.embed k).comp (D.transition (h.trans h')) x
  rw [D.embed_comp_transition h', ← NonUnitalAlgHom.comp_apply, D.embed_comp_transition h,
    D.embed_comp_transition (h.trans h')]

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def toAmbient (n : ℤ) (i : X) : NonUnitalK 𝕜 (I := E i) n →+ NonUnitalK 𝕜 (I := A) n :=
  nonUnitalKComparisonMap (D.embed i) (D.isEmbedding i).continuous n

def transitionK (n : ℤ) (i k : X) (h : i ≤ k) : NonUnitalK 𝕜 (I := E i) n →+ NonUnitalK 𝕜 (I := E k) n :=
  nonUnitalKComparisonMap (D.transition h) (D.continuous_transition h) n

omit [OrderBot X] in
theorem toAmbient_transitionK (n : ℤ) {i k : X} (h : i ≤ k) (x : NonUnitalK 𝕜 (I := E i) n) :
    D.toAmbient n k (D.transitionK n i k h x) = D.toAmbient n i x := by
  have hc : Continuous ((D.embed k).comp (D.transition h)) :=
    (D.isEmbedding k).continuous.comp (D.continuous_transition h)
  have he := nonUnitalKComparisonMap_comp n (D.transition h) (D.embed k)
    (D.continuous_transition h) (D.isEmbedding k).continuous hc
  exact DFunLike.congr_fun (he.symm.trans (nonUnitalKComparisonMap_congr n (D.embed_comp_transition h)
    hc (D.isEmbedding i).continuous)) x

instance directedSystemK (n : ℤ) :
    DirectedSystem (fun i : X => NonUnitalK 𝕜 (I := E i) n) (fun i k h => D.transitionK n i k h) where
  map_self i x := by
    have hc : Continuous (NonUnitalAlgHom.id 𝕜 (E i)) := continuous_id
    exact DFunLike.congr_fun ((nonUnitalKComparisonMap_congr n (D.transition_self i)
      (D.continuous_transition le_rfl) hc).trans (nonUnitalKComparisonMap_id n hc)) x
  map_map k j i h h' x := by
    have hc : Continuous ((D.transition h').comp (D.transition h)) :=
      (D.continuous_transition h').comp (D.continuous_transition h)
    have he := nonUnitalKComparisonMap_comp n (D.transition h) (D.transition h')
      (D.continuous_transition h) (D.continuous_transition h') hc
    exact DFunLike.congr_fun (he.symm.trans
      (nonUnitalKComparisonMap_congr n (D.transition_comp h h') hc
        (D.continuous_transition (h.trans h')))) x

abbrev KLimit (n : ℤ) :=
  AddCommGroup.DirectLimit (fun i : X => NonUnitalK 𝕜 (I := E i) n) (D.transitionK n)

def limitMap (n : ℤ) : D.KLimit n →+ NonUnitalK 𝕜 (I := A) n :=
  AddCommGroup.DirectLimit.lift _ _ _ (D.toAmbient n) (fun _ _ h x => D.toAmbient_transitionK n h x)

omit [OrderBot X] in
theorem limitMap_of (n : ℤ) (i : X) (x : NonUnitalK 𝕜 (I := E i) n) :
    D.limitMap n (AddCommGroup.DirectLimit.of _ _ i x) = D.toAmbient n i x :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

private def finiteCorner (s : Finset X) := (D.embed (s.sup id)).range

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [∀ (x : X), IsScalarTower 𝕜 (E x) (E x)] [∀ (x : X), SMulCommClass 𝕜 (E x) (E x)] [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
private theorem finiteCorner_mono : Monotone D.finiteCorner :=
  fun _ _ h => D.range_mono (Finset.sup_mono h)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [∀ (x : X), IsScalarTower 𝕜 (E x) (E x)] [∀ (x : X), SMulCommClass 𝕜 (E x) (E x)] [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
private theorem dense_finiteCorner : Dense (⋃ s, (D.finiteCorner s : Set A)) := by
  apply D.dense_iUnion.mono
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨{i}, ?_⟩
  have he : ({i} : Finset X).sup id = i := Finset.sup_singleton
  change x ∈ (D.embed (({i} : Finset X).sup id)).range
  rw [he]
  exact hi

variable [CompleteSpace A] [∀ i, CompleteSpace (E i)]

theorem exists_toAmbient_eq (n : ℤ) (x : NonUnitalK 𝕜 (I := A) n) :
    ∃ (i : X) (y : NonUnitalK 𝕜 (I := E i) n), D.toAmbient n i y = x := by
  obtain ⟨s, y, hy⟩ := exists_nonUnitalKComparisonMap_eq_of_finiteCorners D.finiteCorner D.finiteCorner_mono
    (fun s => D.isClosed_range (s.sup id)) D.dense_finiteCorner (fun s => E (s.sup id))
    (fun s => D.embed (s.sup id)) (fun s => D.isEmbedding (s.sup id)) (fun _ _ h => h) n x
  exact ⟨s.sup id, y, hy⟩

include D in
theorem subsingleton_toAmbient_of_stages (n : ℤ) (h : ∀ i, Subsingleton (NonUnitalK 𝕜 (I := E i) n)) :
    Subsingleton (NonUnitalK 𝕜 (I := A) n) := by
  have hz (x : NonUnitalK 𝕜 (I := A) n) : x = 0 := by
    obtain ⟨i, y, rfl⟩ := D.exists_toAmbient_eq n x
    have hy := (h i).elim y 0
    rw [hy, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

omit [∀ (i : X), CompleteSpace (E i)] in
private theorem exists_finiteStage_eq_zero (n : ℤ) (s : Finset X) (x : NonUnitalK 𝕜 (I := E (s.sup id)) n)
    (hx : D.toAmbient n (s.sup id) x = 0) :
    ∃ (t : Finset X) (h : s ⊆ t), D.transitionK n (s.sup id) (t.sup id) (Finset.sup_mono h) x = 0 := by
  obtain ⟨t, h, q, hq, hc, hzero⟩ := exists_nonUnitalKComparisonMap_eq_zero_of_finiteCorners
    D.finiteCorner D.finiteCorner_mono (fun s => D.isClosed_range (s.sup id)) D.dense_finiteCorner
    (fun s => E (s.sup id)) (fun s => D.embed (s.sup id)) (fun s => D.isEmbedding (s.sup id))
    (fun _ => rfl) n s x hx
  have he : q = D.transition (Finset.sup_mono h : s.sup id ≤ t.sup id) := by
    apply NonUnitalAlgHom.ext
    intro z
    exact (D.isEmbedding (t.sup id)).injective (DFunLike.congr_fun
      (hc.trans (D.embed_comp_transition (Finset.sup_mono h : s.sup id ≤ t.sup id)).symm) z)
  exact ⟨t, h, (DFunLike.congr_fun (nonUnitalKComparisonMap_congr n he hq
    (D.continuous_transition (Finset.sup_mono h))) x).symm.trans hzero⟩

omit [∀ (i : X), CompleteSpace (E i)] in
theorem exists_transitionK_eq_zero (n : ℤ) (i : X) (x : NonUnitalK 𝕜 (I := E i) n)
    (hx : D.toAmbient n i x = 0) :
    ∃ (k : X) (h : i ≤ k), D.transitionK n i k h x = 0 := by
  let s : Finset X := {i}
  have he : s.sup id = i := Finset.sup_singleton
  revert x hx
  rw [← he]
  intro x hx
  obtain ⟨t, h, hzero⟩ := D.exists_finiteStage_eq_zero n s x hx
  exact ⟨t.sup id, Finset.sup_mono h, hzero⟩

theorem limitMap_bijective (n : ℤ) : Function.Bijective (D.limitMap n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih i x =>
      intro hx
      rw [D.limitMap_of] at hx
      obtain ⟨k, h, hz⟩ := D.exists_transitionK_eq_zero n i x hx
      exact (AddCommGroup.DirectLimit.of_f (G := fun i => NonUnitalK 𝕜 (I := E i) n)
        (f := D.transitionK n) h x).symm.trans (by rw [hz, map_zero])
  · intro x
    obtain ⟨i, y, hy⟩ := D.exists_toAmbient_eq n x
    exact ⟨AddCommGroup.DirectLimit.of _ _ i y, (D.limitMap_of n i y).trans hy⟩

def limitEquiv (n : ℤ) : D.KLimit n ≃+ NonUnitalK 𝕜 (I := A) n :=
  AddEquiv.ofBijective (D.limitMap n) (D.limitMap_bijective n)

end NonUnitalKExhaustion

end Bost.Analytic
