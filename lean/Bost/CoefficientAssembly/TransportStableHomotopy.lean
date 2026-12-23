module

public import Bost.CoefficientAssembly.TransportThickProjection

@[expose] public section

noncomputable section
open scoped Classical Topology unitInterval
open Matrix Bost.CoefficientAssembly

namespace Bost.CrossedProduct.TransportThickNerve

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}
  {X Z : Type*} [MulAction G X] [TopologicalSpace X] [TopologicalSpace Z]
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def zeroProj {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → X) :
    CrossedPositioned α X ι :=
  ⟨(x, ⟨0, zero_mul _⟩), (mem_crossedEndomorphisms _ _).2 (MatchesPositions.zero x x)⟩

def block (p : CrossedPositioned α X ι) (q : CrossedPositioned α X κ) :
    CrossedPositioned α X (ι ⊕ κ) := by
  refine ⟨(Sum.elim p.val.1 q.val.1, ⟨fromBlocks p.val.2.val 0 0 q.val.2.val, ?_⟩), ?_⟩
  · simp [Matrix.fromBlocks_multiply, p.val.2.property, q.val.2.property]
  · apply (mem_crossedEndomorphisms _ _).2
    rintro (i | i) (j | j) g h
    · exact (mem_crossedEndomorphisms _ _).1 p.property i j g h
    · exact (h rfl).elim
    · exact (h rfl).elim
    · exact (mem_crossedEndomorphisms _ _).1 q.property i j g h

theorem continuous_zeroProj {ι : Type} [Fintype ι] [DecidableEq ι] :
    Continuous (zeroProj (α := α) (X := X) (ι := ι)) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

theorem continuous_block {p : Z → CrossedPositioned α X ι} {q : Z → CrossedPositioned α X κ}
    (hp : Continuous p) (hq : Continuous q) : Continuous fun z => block (p z) (q z) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply continuous_pi
    rintro (i | i)
    · exact (continuous_apply i).comp hp.subtype_val.fst
    · exact (continuous_apply i).comp hq.subtype_val.fst
  · apply Continuous.subtype_mk
    apply continuous_matrix
    rintro (i | i) (j | j)
    · exact hp.subtype_val.snd.subtype_val.matrix_elem i j
    · exact continuous_const
    · exact continuous_const
    · exact hq.subtype_val.snd.subtype_val.matrix_elem i j

def rotationHomotopy {p : C(Z, CrossedPositioned α X ι)} {q : C(Z, CrossedPositioned α X κ)}
    (u : TransportIsoFamily p q) :
    (⟨fun z => block (p z) (zeroProj (q z).val.1), continuous_block p.continuous
      (continuous_zeroProj.comp q.continuous.subtype_val.fst)⟩ :
        C(Z, CrossedPositioned α X (ι ⊕ κ))).Homotopy
    ⟨fun z => block (zeroProj (p z).val.1) (q z),
      continuous_block (continuous_zeroProj.comp p.continuous.subtype_val.fst) q.continuous⟩ where
  toContinuousMap := u.rotation
  map_zero_left z := Subtype.ext (Prod.ext rfl (Subtype.ext (u.rotation_zero z)))
  map_one_left z := Subtype.ext (Prod.ext rfl (Subtype.ext (u.rotation_one z)))

variable [CompactSpace Z] [T2Space Z]
  (f : C(I × Z, Realization α (Proper.Simplex G))) (b : Proper.Simplex G)
  {m : ℕ} (p q : C(Z, CrossedPositioned α (Proper.Simplex G) (Fin m)))

def sliceParameter (t : I) : C(Z, I × Z) := ⟨fun z => (t,z), continuous_const.prodMk continuous_id⟩

def sliceIso (t : I) (p : C(Z, CrossedPositioned α (Proper.Simplex G) (Fin m)))
    (h : ∀ z, f (t,z) = vertex (p z)) : TransportIsoFamily p ((gluedFamily f b).comp (sliceParameter t)) :=
  gluedFamily_vertexIso f (sliceParameter t) p h b

def stabilize (p : C(Z, CrossedPositioned α (Proper.Simplex G) (Fin m))) :
    C(Z, CrossedPositioned α (Proper.Simplex G) (Fin m ⊕ (Σ i : chartIndex f, Fin i.val.2))) :=
  ⟨fun z => block (p z) (zeroProj (fun _ => b)), continuous_block p.continuous continuous_const⟩

def movePad {η : Type} [Fintype η] [DecidableEq η] (x : C(Z, η → Proper.Simplex G)) :
    C(I × Z, η → Proper.Simplex G) :=
  ⟨fun w i => Proper.straight w.1 b (x w.2 i),
    continuous_pi fun i => (Proper.cont_straight b).comp (continuous_fst.prodMk
      ((continuous_apply i).comp (x.continuous.comp continuous_snd)))⟩

theorem movePad_zero {η : Type} [Fintype η] [DecidableEq η]
    (x : C(Z, η → Proper.Simplex G)) (z : Z) : movePad b x (0,z) = x z :=
  funext fun _ => Proper.val_injective (EFin.mix_zero _ _)

theorem movePad_one {η : Type} [Fintype η] [DecidableEq η]
    (x : C(Z, η → Proper.Simplex G)) (z : Z) : movePad b x (1,z) = fun _ => b :=
  funext fun _ => Proper.val_injective (EFin.mix_one _ _)

def stableVertexHomotopy (h₀ : ∀ z, f (0,z) = vertex (p z)) (h₁ : ∀ z, f (1,z) = vertex (q z)) :
    (stabilize f b p).Homotopy (stabilize f b q) := by
  let V := gluedFamily f b
  let V₀ := V.comp (sliceParameter 0)
  let V₁ := V.comp (sliceParameter 1)
  let ZL := zeroProj (α := α) (ι := Fin m) (fun _ => b)
  let ZR := zeroProj (α := α) (ι := Σ i : chartIndex f, Fin i.val.2) (fun _ => b)
  let L₀ : C(Z, (Σ i : chartIndex f, Fin i.val.2) → Proper.Simplex G) :=
    ⟨fun z => (V₀ z).val.1, V₀.continuous.subtype_val.fst⟩
  let L₁ : C(Z, (Σ i : chartIndex f, Fin i.val.2) → Proper.Simplex G) :=
    ⟨fun z => (V₁ z).val.1, V₁.continuous.subtype_val.fst⟩
  let P : C(Z, Fin m → Proper.Simplex G) := ⟨fun z => (p z).val.1, p.continuous.subtype_val.fst⟩
  let Q : C(Z, Fin m → Proper.Simplex G) := ⟨fun z => (q z).val.1, q.continuous.subtype_val.fst⟩
  let A₀ := rotationHomotopy (sliceIso f b 0 p h₀)
  let A₁ := rotationHomotopy (sliceIso f b 1 q h₁)
  let rightMove (a : C(Z, CrossedPositioned α (Proper.Simplex G) (Fin m)))
      (l : C(Z, (Σ i : chartIndex f, Fin i.val.2) → Proper.Simplex G)) :
      (⟨fun z => block (a z) (zeroProj (l z)), continuous_block a.continuous
        (continuous_zeroProj.comp l.continuous)⟩ :
        C(Z, CrossedPositioned α (Proper.Simplex G) (Fin m ⊕ (Σ i : chartIndex f, Fin i.val.2)))).Homotopy
      (stabilize f b a) :=
    { toFun := fun w => block (a w.2) (zeroProj (movePad b l w))
      continuous_toFun := continuous_block (a.continuous.comp continuous_snd)
        (continuous_zeroProj.comp (movePad b l).continuous)
      map_zero_left := fun z => by change block _ (zeroProj (movePad b l (0,z))) = _; rw [movePad_zero]; rfl
      map_one_left := fun z => by change block _ (zeroProj (movePad b l (1,z))) = _; rw [movePad_one]; rfl }
  let leftMove (a : C(Z, CrossedPositioned α (Proper.Simplex G) (Σ i : chartIndex f, Fin i.val.2)))
      (l : C(Z, Fin m → Proper.Simplex G)) :
      (⟨fun z => block (zeroProj (l z)) (a z), continuous_block (continuous_zeroProj.comp l.continuous)
        a.continuous⟩ :
        C(Z, CrossedPositioned α (Proper.Simplex G) (Fin m ⊕ (Σ i : chartIndex f, Fin i.val.2)))).Homotopy
      ⟨fun z => block ZL (a z), continuous_block continuous_const a.continuous⟩ :=
    { toFun := fun w => block (zeroProj (movePad b l w)) (a w.2)
      continuous_toFun := continuous_block (continuous_zeroProj.comp (movePad b l).continuous)
        (a.continuous.comp continuous_snd)
      map_zero_left := fun z => by change block (zeroProj (movePad b l (0,z))) _ = _; rw [movePad_zero]; rfl
      map_one_left := fun z => by change block (zeroProj (movePad b l (1,z))) _ = _; rw [movePad_one]; rfl }
  let mid :
      (⟨fun z => block ZL (V₀ z), continuous_block continuous_const V₀.continuous⟩ :
        C(Z, CrossedPositioned α (Proper.Simplex G) (Fin m ⊕ (Σ i : chartIndex f, Fin i.val.2)))).Homotopy
      ⟨fun z => block ZL (V₁ z), continuous_block continuous_const V₁.continuous⟩ :=
    { toFun := fun w => block ZL (V w)
      continuous_toFun := continuous_block continuous_const V.continuous
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  exact (((((rightMove p L₀).symm.trans A₀).trans (leftMove V₀ P)).trans mid).trans
    (leftMove V₁ Q).symm).trans (A₁.symm.trans (rightMove q L₁))

end Bost.CrossedProduct.TransportThickNerve
