module

public import Bost.CoefficientAssembly.TransportThickAppend
public import Bost.CoefficientAssembly.UnitTelescopeCompact

@[expose] public section

noncomputable section
open scoped Classical Topology unitInterval Topology.Homotopy
open Topology ContinuousMap
open Bost.CrossedProduct.TransportThickNerve (Weights pushWeights continuous_pushWeights appendWeights
  appendFace appendFace_last appendFace_castSucc appendWeights_push continuous_appendWeights
  appendWeights_zero appendWeights_one terminalFace terminalFace_apply singletonWeights)

namespace Bost.CoefficientAssembly.MonoidActionBar

variable {M X : Type*} [Monoid M] [MulAction M X]

abbrev Chain (M X : Type*) [Monoid M] [MulAction M X] (q : ℕ) :=
  {p : (Fin (q+1) → X) × (Fin (q+1) → Fin (q+1) → M) //
    (∀ i j, j ≤ i → p.2 i j = 1) ∧
    (∀ i j k, i ≤ j → j ≤ k → p.2 i j * p.2 j k = p.2 i k) ∧
    (∀ i j, i ≤ j → p.2 i j • p.1 j = p.1 i)}

def Chain.precomp {r s : ℕ} (p : Chain M X s) (f : Fin (r+1) ↪o Fin (s+1)) : Chain M X r :=
  ⟨(p.val.1 ∘ f, fun i j => p.val.2 (f i) (f j)),
    fun i j h => p.property.1 _ _ (f.monotone h),
    fun i j k h hk => p.property.2.1 _ _ _ (f.monotone h) (f.monotone hk),
    fun i j h => p.property.2.2 _ _ (f.monotone h)⟩

abbrev Labels (M : Type*) [Monoid M] (q : ℕ) :=
  {l : Fin (q+1) → Fin (q+1) → M //
    (∀ i j, j ≤ i → l i j = 1) ∧ (∀ i j k, i ≤ j → j ≤ k → l i j * l j k = l i k)}

def chainEnding (q : ℕ) : Chain M X q ≃ Labels M q × X where
  toFun p := (⟨p.val.2,p.property.1,p.property.2.1⟩, p.val.1 (Fin.last q))
  invFun r := ⟨(fun i => r.1.val i (Fin.last q) • r.2, r.1.val), r.1.property.1, r.1.property.2,
    by
      intro i j h
      rw [← mul_smul, r.1.property.2 i j (Fin.last q) h (Fin.le_last j)]⟩
  left_inv p := Subtype.ext (Prod.ext (funext fun i => p.property.2.2 i (Fin.last q) (Fin.le_last i)) rfl)
  right_inv r := Prod.ext rfl (by
    change r.1.val (Fin.last q) (Fin.last q) • r.2 = r.2
    rw [r.1.property.1 _ _ le_rfl, one_smul])

theorem chainEnding_precomp {r s : ℕ} (p : Chain M X s) (f : Fin (r+1) ↪o Fin (s+1)) :
    (chainEnding r (p.precomp f)).2 =
      (chainEnding s p).1.val (f (Fin.last r)) (Fin.last s) • (chainEnding s p).2 :=
  (p.property.2.2 (f (Fin.last r)) (Fin.last s) (Fin.le_last _)).symm

def chainEndingHomeomorph [TopologicalSpace M] [TopologicalSpace X] [ContinuousSMul M X] (q : ℕ) :
    Chain M X q ≃ₜ Labels M q × X where
  toEquiv := chainEnding q
  continuous_toFun := (continuous_subtype_val.snd.subtype_mk (fun p => ⟨p.property.1, p.property.2.1⟩)).prodMk
    ((continuous_apply (Fin.last q)).comp continuous_subtype_val.fst)
  continuous_invFun := by
    have hp (i : Fin (q+1)) : Continuous fun p : Labels M q × X => p.1.val i (Fin.last q) • p.2 :=
      by
        have hl : Continuous fun p : Labels M q × X => p.1.val i (Fin.last q) :=
          (continuous_apply (Fin.last q)).comp ((continuous_apply i).comp continuous_fst.subtype_val)
        exact hl.smul continuous_snd
    exact continuous_induced_rng.mpr ((continuous_pi hp).prodMk continuous_fst.subtype_val)

abbrev Pieces (M X : Type*) [Monoid M] [MulAction M X] := Σ q : ℕ, Chain M X q × Weights q

inductive Rel (M X : Type*) [Monoid M] [MulAction M X] : Pieces M X → Pieces M X → Prop
  | face {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) (p : Chain M X s) (w : Weights r) :
      Rel M X ⟨r,p.precomp f,w⟩ ⟨s,p,pushWeights f w⟩

abbrev Realization (M X : Type*) [Monoid M] [MulAction M X] := Quot (Rel M X)

def realize (P : Pieces M X) : Realization M X := Quot.mk _ P

theorem face_realize {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) (p : Chain M X s) (w : Weights r) :
    realize ⟨r,p.precomp f,w⟩ = realize ⟨s,p,pushWeights f w⟩ :=
  Quot.sound (Rel.face f p w)

def appendPointList {q : ℕ} (p : Chain M M q) : Fin (q+2) → M := Fin.snoc p.val.1 1

def appendTransition {q : ℕ} (p : Chain M M q) : Fin (q+2) → Fin (q+2) → M :=
  Fin.snoc (fun i => Fin.snoc (p.val.2 i) (p.val.1 i)) (fun _ => 1)

lemma not_last_le_castSucc {q : ℕ} {i : Fin (q+1)} :
    ¬ Fin.last (q+1) ≤ i.castSucc := not_le_of_gt (Fin.castSucc_lt_last _)

def appendUnit {q : ℕ} (p : Chain M M q) : Chain M M (q+1) := by
  refine ⟨(appendPointList p, appendTransition p), ?_, ?_, ?_⟩
  · intro i j hij
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · simp [appendTransition]
    · simp [appendTransition]
    · exact (not_last_le_castSucc hij).elim
    · simpa [appendTransition] using p.property.1 _ _ (Fin.castSucc_le_castSucc_iff.mp hij)
  · intro i j k hij hjk
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> cases k using Fin.lastCases
    · simp [appendTransition]
    · exact (not_last_le_castSucc hjk).elim
    · exact (not_last_le_castSucc hij).elim
    · exact (not_last_le_castSucc hij).elim
    · simp [appendTransition]
    · exact (not_last_le_castSucc hjk).elim
    · simpa [appendTransition] using p.property.2.2 _ _ (Fin.castSucc_le_castSucc_iff.mp hij)
    · simpa [appendTransition] using p.property.2.1 _ _ _
        (Fin.castSucc_le_castSucc_iff.mp hij) (Fin.castSucc_le_castSucc_iff.mp hjk)
  · intro i j hij
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · simp [appendTransition, appendPointList]
    · exact (not_last_le_castSucc hij).elim
    · simp [appendTransition, appendPointList]
    · simpa [appendTransition, appendPointList] using p.property.2.2 _ _ (Fin.castSucc_le_castSucc_iff.mp hij)

private theorem appendUnit_face {r s : ℕ} (p : Chain M M s) (f : Fin (r+1) ↪o Fin (s+1)) :
    (appendUnit p).precomp (appendFace f) = appendUnit (p.precomp f) := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    induction i using Fin.lastCases <;> simp [Chain.precomp, appendUnit, appendPointList]
  · funext i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [Chain.precomp, appendUnit, appendTransition]

variable [TopologicalSpace M]

theorem continuous_appendUnit (q : ℕ) : Continuous (appendUnit (M := M) (q := q)) := by
  apply continuous_induced_rng.mpr
  have hx (i : Fin (q+1)) : Continuous fun p : Chain M M q => p.val.1 i :=
    (continuous_apply i).comp continuous_subtype_val.fst
  have hf (i j : Fin (q+1)) : Continuous fun p : Chain M M q => p.val.2 i j :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val.snd)
  have hp : Continuous fun p : Chain M M q => appendPointList p := continuous_pi fun i => by
    cases i using Fin.lastCases
    · simpa [appendPointList] using (continuous_const : Continuous fun _ : Chain M M q => (1 : M))
    · simpa [appendPointList] using hx _
  have ha : Continuous fun p : Chain M M q => appendTransition p := continuous_pi fun i =>
    continuous_pi fun j => by
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · simpa [appendTransition] using (continuous_const : Continuous fun _ : Chain M M q => (1 : M))
      · simpa [appendTransition] using (continuous_const : Continuous fun _ : Chain M M q => (1 : M))
      · simpa [appendTransition] using hx _
      · simpa [appendTransition] using hf _ _
  exact hp.prodMk ha

def unitChain : Chain M M 0 := ⟨(fun _ => 1, fun _ _ => 1), by simp⟩

def unitVertex : Realization M M := realize ⟨0,unitChain,singletonWeights⟩

def moved (t : I) (p : Pieces M M) : Realization M M :=
  realize ⟨p.1+1, appendUnit p.2.1, appendWeights p.2.2 t⟩

theorem moved_rel (t : I) {p q : Pieces M M} (h : Rel M M p q) :
    moved t p = moved t q := by
  cases h with
  | face f p w =>
    have h := face_realize (appendFace f) (appendUnit p) (appendWeights w t)
    rw [appendUnit_face, ← appendWeights_push] at h
    exact h

theorem moved_zero (p : Pieces M M) : moved 0 p = realize p := by
  rcases p with ⟨q,p,w⟩
  unfold moved
  have h := (face_realize Fin.castSuccOrderEmb (appendUnit p) w).symm
  rw [← appendWeights_zero] at h
  have he : (appendUnit p).precomp Fin.castSuccOrderEmb = p := by
    apply Subtype.ext
    ext i j <;> simp [Chain.precomp, appendUnit, appendPointList, appendTransition]
  exact h.trans (congrArg (fun c : Chain M M q => realize ⟨q,c,w⟩) he)

theorem moved_one (p : Pieces M M) : moved 1 p = unitVertex (M := M) := by
  rcases p with ⟨q,p,w⟩
  unfold moved
  have h := (face_realize (terminalFace q) (appendUnit p) singletonWeights).symm
  rw [← appendWeights_one w] at h
  have he : (appendUnit p).precomp (terminalFace q) = unitChain (M := M) := by
    apply Subtype.ext
    ext i j <;> simp [Chain.precomp, appendUnit, appendPointList, appendTransition, terminalFace_apply, unitChain]
  exact h.trans (congrArg (fun c : Chain M M 0 => realize ⟨0,c,singletonWeights⟩) he)

def contract : (ContinuousMap.id (Realization M M)).Homotopy
    (ContinuousMap.const (Realization M M) unitVertex) where
  toFun w := Quot.liftOn w.2 (moved w.1) (fun _ _ => moved_rel w.1)
  continuous_toFun := by
    apply isQuotientMap_quot_mk.continuous_lift_prod_right
    apply Bost.Proper.prod_sigma
    intro q
    have hc : Continuous fun w : I × (Chain M M q × Weights q) => appendUnit w.2.1 :=
      (continuous_appendUnit q).comp continuous_snd.fst
    have hw : Continuous fun w : I × (Chain M M q × Weights q) => appendWeights w.2.2 w.1 :=
      (continuous_appendWeights q).comp (continuous_fst.prodMk continuous_snd.snd)
    change Continuous fun w : I × (Chain M M q × Weights q) =>
      realize ⟨q+1, appendUnit w.2.1, appendWeights w.2.2 w.1⟩
    exact continuous_quot_mk.comp ((continuous_sigmaMk (i := q+1)).comp (hc.prodMk hw))
  map_zero_left x := Quot.inductionOn x moved_zero
  map_one_left x := Quot.inductionOn x moved_one

variable {Y : Type*} [MulAction M Y] [TopologicalSpace X] [TopologicalSpace Y]

def mapChain {q : ℕ} (g : C(X,Y)) (hg : ∀ (m : M) x, g (m • x) = m • g x) (p : Chain M X q) :
    Chain M Y q :=
  ⟨(g ∘ p.val.1, p.val.2), p.property.1, p.property.2.1,
    fun i j h => (hg _ _).symm.trans (congrArg g (p.property.2.2 i j h))⟩

theorem continuous_mapChain (q : ℕ) (g : C(X,Y)) (hg : ∀ (m : M) x, g (m • x) = m • g x) :
    Continuous (mapChain (q := q) g hg) :=
  continuous_induced_rng.mpr ((continuous_pi fun i => g.continuous.comp
    ((continuous_apply i).comp continuous_subtype_val.fst)).prodMk continuous_subtype_val.snd)

def mapPiece (g : C(X,Y)) (hg : ∀ (m : M) x, g (m • x) = m • g x) (p : Pieces M X) : Pieces M Y :=
  ⟨p.1, mapChain g hg p.2.1, p.2.2⟩

def mapAction (g : C(X,Y)) (hg : ∀ (m : M) x, g (m • x) = m • g x) :
    C(Realization M X, Realization M Y) :=
  ⟨Quot.lift (fun p => realize (mapPiece g hg p)) (fun _ _ h => by
    cases h with
    | face f p w => exact face_realize f (mapChain g hg p) w),
    isQuotientMap_quot_mk.continuous_iff.mpr <| continuous_quot_mk.comp <|
      continuous_sigma_iff.mpr (fun q => (continuous_sigmaMk (i := q)).comp
        (((continuous_mapChain q g hg).comp continuous_fst).prodMk continuous_snd))⟩

abbrev Base (M : Type*) [Monoid M] := Realization M PUnit

def projection : C(Realization M X, Base M) :=
  mapAction (ContinuousMap.const X PUnit.unit) (fun _ _ => Subsingleton.elim _ _)

variable [ContinuousMul M]

def rightStabilize (u : M) : C(Realization M M, Realization M M) :=
  mapAction (UnitTelescope.rightStep u) (fun m x => mul_assoc m x u)

theorem compact_nullhomotopic {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (u : M) (g : C(Z, UnitTelescope.Telescope (rightStabilize u))) :
    ∃ z, g.Homotopic (ContinuousMap.const Z z) := by
  let R := rightStabilize u
  obtain ⟨n,p,h⟩ := UnitTelescope.homotopic_into_stage R g unitVertex
  let S := UnitTelescope.stage R n
  refine ⟨S unitVertex, h.trans ?_⟩
  exact (Homotopic.refl S).comp ((show (ContinuousMap.id _).Homotopic (ContinuousMap.const _ unitVertex)
    from ⟨contract⟩).comp (Homotopic.refl p))

end Bost.CoefficientAssembly.MonoidActionBar
