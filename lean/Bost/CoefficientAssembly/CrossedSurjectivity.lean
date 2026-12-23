module

public import Bost.CoefficientAssembly.CrossedLimit
public import Bost.TopK.Sized

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy Matrix.Norms.Operator
open Matrix Bost.Spec Bost.Telescope GenLoop

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A}
  {ι κ τ N : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
  {X : Type*} [TopologicalSpace X] [MulAction G X]

abbrev CrossedCubes (α : IsometricAction 𝕜 G A) (x : X) (ι N : Type)
    [Fintype ι] [DecidableEq ι] :=
  Ω^ N (CrossedProjections α X ι) (crossedBasepoint x)

def crossedImage {x : X} (p : CrossedCubes α x ι N) :
    TopK.Cubes (CrossedProduct α) ι N :=
  Spec.post crossedUnposition continuous_crossedUnposition (crossedUnposition_basepoint x) p

def crossedPlaceWith (y : κ ⊕ κ → X) (e : ι ⊕ κ ≃ τ)
    (p : CrossedPositioned α X (ι ⊕ ι)) : CrossedPositioned α X (τ ⊕ τ) := by
  let re := (pair e.symm).trans (interleave ι κ)
  let pos := Sum.elim p.val.1 y
  refine ⟨(pos ∘ re, TopK.relabel e (TopK.blockSum p.val.2 (TopK.reference _ κ))), ?_⟩
  let f := continuousDiagonal α
  change Ctrl (pos ∘ re) (((fromBlocks p.val.2.val 0 0 (TopK.reference _ κ).val).map f).submatrix re re)
  have hzero₁ : (0 : Matrix (ι ⊕ ι) (κ ⊕ κ) (CrossedProduct α)).map f = 0 := by
    ext1 i j
    exact map_zero f
  have hzero₂ : (0 : Matrix (κ ⊕ κ) (ι ⊕ ι) (CrossedProduct α)).map f = 0 := by
    ext1 i j
    exact map_zero f
  have href : (TopK.reference (CrossedProduct α) κ).val.map f =
      (TopK.reference (Ell1 G (CrossedProduct α)) κ).val := TopK.onBase f
  rw [fromBlocks_map, hzero₁, hzero₂, href]
  exact (Ctrl.fromBlocks p.property (reference_controlled y)).reindex re.symm

def crossedPlacePositioned (x : X) (e : ι ⊕ κ ≃ τ)
    (p : CrossedPositioned α X (ι ⊕ ι)) : CrossedPositioned α X (τ ⊕ τ) :=
  crossedPlaceWith (fun _ => x) e p

omit [BottData 𝕜] in
theorem continuous_crossedPlaceWith {Z : Type*} [TopologicalSpace Z]
    (e : ι ⊕ κ ≃ τ) {p : Z → CrossedPositioned α X (ι ⊕ ι)} {y : Z → (κ ⊕ κ → X)}
    (hp : Continuous p) (hy : Continuous y) : Continuous fun z => crossedPlaceWith (y z) e (p z) := by
  let re := (pair e.symm).trans (interleave ι κ)
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    change Continuous fun z => Sum.elim (p z).val.1 (y z) (re i)
    cases re i with
    | inl j => exact (continuous_apply j).comp (continuous_fst.comp hp.subtype_val)
    | inr j => exact (continuous_apply j).comp hy
  · exact (TopK.continuous_relabel e).comp
      (TopK.continuous_blockSum (continuous_snd.comp hp.subtype_val)
        (continuous_const (y := TopK.reference (CrossedProduct α) κ)))

omit [BottData 𝕜] in
theorem continuous_crossedPlacePositioned (x : X) (e : ι ⊕ κ ≃ τ) :
    Continuous (crossedPlacePositioned (α := α) x e) :=
  continuous_crossedPlaceWith e continuous_id continuous_const

def crossedPlace (x : X) (e : ι ⊕ κ ≃ τ) : CrossedProjections α X ι → CrossedProjections α X τ :=
  Quotient.map (crossedPlacePositioned x e) fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · change TopK.relabel e (TopK.blockSum p.val.2 (TopK.reference _ κ)) = _
        rw [hp, TopK.blockSum_ref, TopK.relabel_ref]
      · change TopK.relabel e (TopK.blockSum q.val.2 (TopK.reference _ κ)) = _
        rw [hq, TopK.blockSum_ref, TopK.relabel_ref]

omit [BottData 𝕜] in
theorem continuous_crossedPlace (x : X) (e : ι ⊕ κ ≃ τ) :
    Continuous (crossedPlace (α := α) x e) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp (continuous_crossedPlacePositioned x e))

omit [BottData 𝕜] in
theorem crossedPlace_basepoint (x : X) (e : ι ⊕ κ ≃ τ) :
    crossedPlace x e (crossedBasepoint x : CrossedProjections α X ι) = crossedBasepoint x := by
  apply crossedMk_eq_basepoint
  change TopK.relabel e (TopK.blockSum (TopK.reference (CrossedProduct α) ι)
    (TopK.reference (CrossedProduct α) κ)) = _
  rw [TopK.blockSum_ref, TopK.relabel_ref]

omit [BottData 𝕜] in
theorem crossedUnposition_place (x : X) (e : ι ⊕ κ ≃ τ)
    (p : CrossedProjections α X ι) :
    crossedUnposition (crossedPlace x e p) =
      TopK.relabel e (TopK.blockSum (crossedUnposition p) (TopK.reference _ κ)) := by
  induction p using Quotient.inductionOn with
  | _ p => rfl

def crossedCubePlace {x : X} (e : ι ⊕ κ ≃ τ) (p : CrossedCubes α x ι N) :
    CrossedCubes α x τ N :=
  Spec.post (crossedPlace x e) (continuous_crossedPlace x e) (crossedPlace_basepoint x e) p

omit [BottData 𝕜] in
theorem crossedImage_place {x : X} (e : ι ⊕ κ ≃ τ) (p : CrossedCubes α x ι N) :
    crossedImage (crossedCubePlace e p) = TopK.Cubes.place e (crossedImage p) :=
  GenLoop.ext _ _ fun u => crossedUnposition_place x e (p u)

def crossedUnpaddedPositioned (v : Euclid (B 𝕜))
    (p : CrossedPositioned α X (ι ⊕ ι)) : CrossedPositioned α X (Next 𝕜 ι ⊕ Next 𝕜 ι) := by
  let pos := fun i : Next 𝕜 ι => p.val.1 i.1
  refine ⟨(Sum.elim pos pos, TopK.bott v p.val.2), ?_⟩
  change Ctrl (Sum.elim pos pos) (TopK.onMatrix (continuousDiagonal α) (TopK.bott v p.val.2).val)
  have he := congrArg Subtype.val (TopK.onBott (continuousDiagonal α) v p.val.2)
  rw [show TopK.onMatrix (continuousDiagonal α) (TopK.bott v p.val.2).val =
    (TopK.bott v (forget (embedPositioned p))).val from he]
  exact bott_controlled v (forget (embedPositioned p)) (embedPositioned p).property

theorem continuous_crossedUnpaddedPositioned :
    Continuous fun w : Euclid (B 𝕜) × CrossedPositioned α X (ι ⊕ ι) =>
      crossedUnpaddedPositioned w.1 w.2 := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply continuous_pi
    rintro (i | i)
    · exact (continuous_apply i.1).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    · exact (continuous_apply i.1).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  · exact TopK.continuous_bott (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
      continuous_fst

def crossedUnpaddedBott (v : Euclid (B 𝕜)) (p : CrossedProjections α X ι) :
    CrossedProjections α X (Next 𝕜 ι) :=
  Quotient.liftOn p (fun r => Quotient.mk _ (crossedUnpaddedPositioned v r)) fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · refine Quotient.sound (Or.inr ⟨?_, ?_⟩)
      · change TopK.bott v p.val.2 = _
        rw [hp, TopK.bott_ref]
      · change TopK.bott v q.val.2 = _
        rw [hq, TopK.bott_ref]

theorem continuous_crossedUnpaddedBott :
    Continuous fun w : Euclid (B 𝕜) × CrossedProjections α X ι => crossedUnpaddedBott w.1 w.2 := by
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  exact continuous_quotient_mk'.comp continuous_crossedUnpaddedPositioned

theorem crossedUnpaddedBott_base (x : X) (v : Euclid (B 𝕜)) :
    crossedUnpaddedBott v (crossedBasepoint x : CrossedProjections α X ι) = crossedBasepoint x :=
  crossedMk_eq_basepoint x _ (TopK.bott_ref v)

theorem crossedUnpaddedBott_outer (x : X) {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖)
    (p : CrossedProjections α X ι) : crossedUnpaddedBott v p = crossedBasepoint x := by
  induction p using Quotient.inductionOn with
  | _ p => exact crossedMk_eq_basepoint x _ (TopK.bott_outer hv _)

theorem crossedUnposition_unpaddedBott (v : Euclid (B 𝕜)) (p : CrossedProjections α X ι) :
    crossedUnposition (crossedUnpaddedBott v p) = TopK.bott v (crossedUnposition p) := by
  induction p using Quotient.inductionOn with
  | _ p => rfl

def crossedCubeSusp {x : X} (p : CrossedCubes α x ι N) :
    CrossedCubes α x (Next 𝕜 ι) (N ⊕ B 𝕜) :=
  Strict.smash (𝕜 := 𝕜) crossedUnpaddedBott continuous_crossedUnpaddedBott
    (crossedUnpaddedBott_base x) (crossedUnpaddedBott_outer x) p

theorem crossedImage_susp {x : X} (p : CrossedCubes α x ι N) :
    crossedImage (crossedCubeSusp p) = TopK.Cubes.susp (𝕜 := 𝕜) (crossedImage p) :=
  GenLoop.ext _ _ fun _ => crossedUnposition_unpaddedBott _ _

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

theorem classAt_mem_range_crossedAssembly (j : ℤ) (a : ℕ)
    (p : CrossedCubes α (Proper.center (⊥ : Subgroup G)).val ι (axis 𝕜 j (a + 1))) :
    TopK.classAt (j := j) a (crossedImage p) ∈ Set.range (crossedAssembly α j) := by
  let x := (Proper.center (⊥ : Subgroup G)).val
  let S := crossedSystem α x
  refine TopK.size_induction j a (fun a {ι} _ _ p =>
    ∀ q : CrossedCubes α x ι (axis 𝕜 j (a + 1)), crossedImage q = p →
      TopK.classAt (j := j) a p ∈ Set.range (crossedAssembly α j)) ?_ ?_ (crossedImage p) p rfl
  · intro a ι _ _ p hp q h
    let r : S.Family j a := crossedCubePlace (fit hp) q
    refine ⟨AddCommGroup.DirectLimit.of _ _ a (S.element r), ?_⟩
    change S.evaluate j (AddCommGroup.DirectLimit.of _ _ a (S.element r)) = _
    rw [BottSystem.evaluate, AddCommGroup.DirectLimit.map_apply_of]
    change TopK.classOf (S.image r) = _
    rw [TopK.classAt_now a p hp]
    exact congrArg TopK.classOf ((crossedImage_place (fit hp) q).trans (congrArg _ h))
  · intro a ι _ _ p ih q h
    rw [← TopK.classAt_susp a p]
    exact ih (crossedCubeSusp q) ((crossedImage_susp q).trans (congrArg _ h))

end Bost.CoefficientAssembly
