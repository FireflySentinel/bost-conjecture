module

public import Bost.CoefficientAssembly.CrossedSurjectivity

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy Matrix.Norms.Operator
open Matrix Bost.Spec Bost.Telescope GenLoop

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A}
  {ι κ τ ρ N : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ρ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq ρ]
  {X : Type*} [TopologicalSpace X] [MulAction G X]

private def placeLabels (e : ι ⊕ κ ≃ τ)
    (y : CrossedPositioned α X (ι ⊕ ι) → κ ⊕ κ → X) :
    CrossedProjections α X ι → CrossedProjections α X τ :=
  Quotient.map (fun p => crossedPlaceWith (y p) e p) fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · change TopK.relabel e (TopK.blockSum p.val.2 (TopK.reference _ κ)) = _
        rw [hp, TopK.blockSum_ref, TopK.relabel_ref]
      · change TopK.relabel e (TopK.blockSum q.val.2 (TopK.reference _ κ)) = _
        rw [hq, TopK.blockSum_ref, TopK.relabel_ref]

private theorem placeLabels_base (x : X) (e : ι ⊕ κ ≃ τ)
    (y : CrossedPositioned α X (ι ⊕ ι) → κ ⊕ κ → X) :
    placeLabels e y (crossedBasepoint x) = crossedBasepoint x := by
  apply crossedMk_eq_basepoint
  change TopK.relabel e (TopK.blockSum (TopK.reference (CrossedProduct α) ι)
    (TopK.reference (CrossedProduct α) κ)) = _
  rw [TopK.blockSum_ref, TopK.relabel_ref]

private theorem placeLabels_continuous {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    (e : ι ⊕ κ ≃ τ) {y : Y × CrossedPositioned α X (ι ⊕ ι) → κ ⊕ κ → X}
    (hy : Continuous y) :
    Continuous fun w : Y × CrossedProjections α X ι => placeLabels e (fun p => y (w.1, p)) w.2 := by
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  exact continuous_quotient_mk'.comp (continuous_crossedPlaceWith e continuous_snd hy)

private def crossedLabelCube {x : X} (e : ι ⊕ κ ≃ τ)
    {y : CrossedPositioned α X (ι ⊕ ι) → κ ⊕ κ → X} (hy : Continuous y)
    (p : CrossedCubes α x ι N) : CrossedCubes α x τ N :=
  Spec.post (placeLabels e y)
    ((placeLabels_continuous (Y := Unit) e (hy.comp continuous_snd)).comp
      ((continuous_const (y := ())).prodMk continuous_id)) (placeLabels_base x e y) p

private theorem crossedPlaceLabel_hom {x : Proper.Simplex G} (e : ι ⊕ κ ≃ τ)
    {y : CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι) → κ ⊕ κ → Proper.Simplex G}
    (hy : Continuous y) (p : CrossedCubes α x ι N) :
    GenLoop.Homotopic (crossedLabelCube e hy p) (crossedCubePlace e p) := by
  let move := fun w : I × CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι) =>
    fun i => Proper.straight w.1 x (y w.2 i)
  have hm : Continuous move := continuous_pi fun i => (Proper.cont_straight x).comp
    (continuous_fst.prodMk (((continuous_apply i).comp hy).comp continuous_snd))
  refine post_hom (fun w => placeLabels e (fun r => move (w.1, r)) (p w.2))
    ((placeLabels_continuous e hm).comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd)))
    ?_ ?_ ?_
  · intro u
    change placeLabels e _ (p u) = placeLabels e y (p u)
    congr 1
    funext r i
    exact Proper.val_injective (EFin.mix_zero _ _)
  · intro u
    change placeLabels e _ (p u) = placeLabels e (fun _ _ => x) (p u)
    congr 1
    funext r i
    exact Proper.val_injective (EFin.mix_one _ _)
  · intro t u hu
    rw [show p u = crossedBasepoint x from p.property u hu]
    exact placeLabels_base x e _

private theorem continuous_labels : Continuous
    (fun p : CrossedPositioned α X (ι ⊕ ι) => p.val.1) :=
  continuous_fst.comp continuous_subtype_val

private theorem swing_controlled (t : I) (p : CrossedPositioned α X (ι ⊕ ι)) :
    (TopK.swing 𝕜 t p.val.2 (TopK.reference (CrossedProduct α) ι)).val ∈
      crossedEndomorphisms α (Sum.elim p.val.1 p.val.1 ∘ interleave ι ι) := by
  let z := p.val.1
  let e := interleave ι ι
  let f := continuousDiagonal α
  let s := TopK.scalarAt 𝕜 (Ell1 G (CrossedProduct α)) (ι ⊕ ι) t
  have hs : Ctrl z s := (Ctrl.one z).smul _
  have hsmap : TopK.onMatrix f (TopK.scalarAt 𝕜 (CrossedProduct α) (ι ⊕ ι) t) = s := by
    change TopK.onMatrix f (((t : ℝ) : 𝕜) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) (CrossedProduct α))) =
      ((t : ℝ) : 𝕜) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) (Ell1 G (CrossedProduct α)))
    have he : TopK.onMatrix f (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) (CrossedProduct α)) = 1 := map_one _
    rw [← he]
    exact Matrix.ext fun i j => f.map_smul _ _
  change Ctrl (Sum.elim z z ∘ e) ((TopK.onMatrix f (TopK.swung
    (TopK.scalarAt 𝕜 (CrossedProduct α) (ι ⊕ ι) t) p.val.2.val
    (TopK.reference (CrossedProduct α) ι).val)).submatrix e e)
  have href : TopK.onMatrix f (TopK.reference (CrossedProduct α) ι).val =
      (TopK.reference (Ell1 G (CrossedProduct α)) ι).val := TopK.onBase f
  simp only [TopK.swung, map_mul, TopK.onTurn, TopK.onBlocks, map_zero, href, map_neg, hsmap]
  have hp : Ctrl z (TopK.onMatrix f p.val.2.val) := p.property
  have hq : Ctrl z (TopK.reference (Ell1 G (CrossedProduct α)) ι).val := reference_controlled z
  have hh := (((turn_controlled hs).mul (hp.fromBlocks hq)).mul (turn_controlled hs.neg)).reindex e.symm
  exact hh

private def swingPositioned (t : I) (p : CrossedPositioned α X (ι ⊕ ι)) :
    CrossedPositioned α X ((ι ⊕ ι) ⊕ (ι ⊕ ι)) :=
  ⟨(Sum.elim p.val.1 p.val.1 ∘ interleave ι ι,
    TopK.swing 𝕜 t p.val.2 (TopK.reference _ ι)), swing_controlled t p⟩

private def swingPlace (t : I) : CrossedProjections α X ι → CrossedProjections α X (ι ⊕ ι) :=
  Quotient.map (swingPositioned t) fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · change TopK.swing 𝕜 t p.val.2 (TopK.reference _ ι) = _
        rw [hp, TopK.swing_self, TopK.blockSum_ref]
      · change TopK.swing 𝕜 t q.val.2 (TopK.reference _ ι) = _
        rw [hq, TopK.swing_self, TopK.blockSum_ref]

private theorem swingPlace_continuous : Continuous
    (fun w : I × CrossedProjections α X ι => swingPlace w.1 w.2) := by
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  apply continuous_quotient_mk'.comp
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · refine continuous_pi fun i => ?_
    change Continuous fun w : I × CrossedPositioned α X (ι ⊕ ι) =>
      Sum.elim w.2.val.1 w.2.val.1 (interleave ι ι i)
    cases interleave ι ι i <;> exact (continuous_apply _).comp
      (continuous_labels.comp continuous_snd)
  · exact TopK.continuous_swing 𝕜 continuous_fst
      (continuous_snd.comp continuous_snd.subtype_val) continuous_const

private theorem swingPlace_base (x : X) (t : I) :
    swingPlace t (crossedBasepoint x : CrossedProjections α X ι) = crossedBasepoint x := by
  apply crossedMk_eq_basepoint
  change TopK.swing 𝕜 t (TopK.reference (CrossedProduct α) ι) (TopK.reference _ ι) = _
  rw [TopK.swing_self, TopK.blockSum_ref]

private theorem swingPlace_zero (p : CrossedProjections α X ι) :
    swingPlace 0 p = placeLabels (Equiv.refl (ι ⊕ ι)) (fun r => r.val.1) p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (Prod.ext (funext fun i => by
      rcases i with ((i | i) | (i | i)) <;> rfl) (by
      change TopK.swing 𝕜 0 p.val.2 (TopK.reference _ ι) =
        TopK.relabel (Equiv.refl _) (TopK.blockSum p.val.2 (TopK.reference _ ι))
      rw [TopK.swing_zero]
      exact (TopK.relabel_refl _).symm))

private theorem swingPlace_one (p : CrossedProjections α X ι) :
    swingPlace 1 p = placeLabels (Equiv.sumComm ι ι) (fun r => r.val.1) p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    apply Prod.ext
    · funext i
      rcases i with ((i | i) | (i | i)) <;> rfl
    · change TopK.swing 𝕜 1 p.val.2 (TopK.reference _ ι) =
        TopK.relabel (Equiv.sumComm ι ι) (TopK.blockSum p.val.2 (TopK.reference _ ι))
      rw [TopK.swing_one, TopK.relabel_swap]

private theorem crossedInterchange {x : Proper.Simplex G} (p : CrossedCubes α x ι N) :
    GenLoop.Homotopic (crossedCubePlace (κ := ι) (Equiv.refl _) p)
      (crossedCubePlace (Equiv.sumComm ι ι) p) := by
  refine (crossedPlaceLabel_hom (Equiv.refl _) continuous_labels p).symm.trans
    (?_ : GenLoop.Homotopic (crossedLabelCube (Equiv.refl _) continuous_labels p) _)
  refine GenLoop.Homotopic.trans ?_ (crossedPlaceLabel_hom (Equiv.sumComm ι ι) continuous_labels p)
  let read : I × (N → I) → I × CrossedProjections α (Proper.Simplex G) ι := fun w => (w.1, p w.2)
  have hc : Continuous read := continuous_fst.prodMk (p.val.continuous.comp continuous_snd)
  exact post_hom ((fun w : I × CrossedProjections α (Proper.Simplex G) ι => swingPlace w.1 w.2) ∘ read)
    (swingPlace_continuous.comp hc)
    (fun u => swingPlace_zero (p u)) (fun u => swingPlace_one (p u)) fun t u hu => by
      change swingPlace t (p u) = crossedBasepoint x
      rw [show p u = crossedBasepoint x from p.property u hu]
      exact swingPlace_base x t

def reindexPositioned (e : ι ≃ κ) (p : CrossedPositioned α X (ι ⊕ ι)) :
    CrossedPositioned α X (κ ⊕ κ) :=
  ⟨(p.val.1 ∘ pair e.symm, TopK.relabel e p.val.2), p.property.reindex (pair e)⟩

def reindexProjection (e : ι ≃ κ) : CrossedProjections α X ι → CrossedProjections α X κ :=
  Quotient.map (reindexPositioned e) fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · change TopK.relabel e p.val.2 = _
        rw [hp, TopK.relabel_ref]
      · change TopK.relabel e q.val.2 = _
        rw [hq, TopK.relabel_ref]

theorem reindexProjection_continuous (e : ι ≃ κ) :
    Continuous (reindexProjection (α := α) (X := X) e) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  apply continuous_quotient_mk'.comp
  apply Continuous.subtype_mk
  exact (continuous_pi fun i => (continuous_apply (pair e.symm i)).comp continuous_labels).prodMk
    ((TopK.continuous_relabel e).comp (continuous_snd.comp continuous_subtype_val))

theorem reindexProjection_base (x : X) (e : ι ≃ κ) :
    reindexProjection e (crossedBasepoint x : CrossedProjections α X ι) = crossedBasepoint x :=
  crossedMk_eq_basepoint x _ (TopK.relabel_ref e)

def crossedCubeReindex {x : X} (e : ι ≃ κ) (p : CrossedCubes α x ι N) : CrossedCubes α x κ N :=
  Spec.post (reindexProjection e) (reindexProjection_continuous e) (reindexProjection_base x e) p

private theorem reindex_place {x : X} (e : ι ⊕ κ ≃ τ) (f : τ ≃ ρ) (p : CrossedCubes α x ι N) :
    crossedCubeReindex f (crossedCubePlace e p) = crossedCubePlace (e.trans f) p := by
  refine GenLoop.ext _ _ fun u => ?_
  change reindexProjection f (crossedPlace x e (p u)) = crossedPlace x (e.trans f) (p u)
  induction p u using Quotient.inductionOn with
  | _ y =>
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (Prod.ext (funext fun i => by cases i <;> rfl) (TopK.relabel_trans _ _ _))

private theorem place_reindex {x : X} (e : ι ≃ κ) (f : κ ⊕ τ ≃ ρ) (p : CrossedCubes α x ι N) :
    crossedCubePlace f (crossedCubeReindex e p) =
      crossedCubePlace ((Equiv.sumCongr e (Equiv.refl τ)).trans f) p := by
  refine GenLoop.ext _ _ fun u => ?_
  change crossedPlace x f (reindexProjection e (p u)) = crossedPlace x _ (p u)
  induction p u using Quotient.inductionOn with
  | _ y =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    apply Prod.ext
    · funext i
      simp only [crossedPlacePositioned, crossedPlaceWith, reindexPositioned, Function.comp_apply,
        pair, Equiv.symm_trans, Equiv.trans_apply, Equiv.sumCongr_symm]
      rcases i with i | i <;> rcases hi : f.symm i with j | j <;> simp [hi, interleave]
    · change TopK.relabel f (TopK.blockSum (TopK.relabel e y.val.2) (TopK.reference _ τ)) =
        TopK.relabel ((Equiv.sumCongr e (Equiv.refl τ)).trans f) (TopK.blockSum y.val.2 (TopK.reference _ τ))
      have hr := TopK.relabel_sum e (Equiv.refl τ) y.val.2 (TopK.reference _ τ)
      rw [TopK.relabel_ref] at hr
      rw [← hr, TopK.relabel_trans]

private theorem place_twice {ω : Type} [Fintype ω] [DecidableEq ω]
    {x : X} (e : ι ⊕ κ ≃ τ) (f : τ ⊕ ρ ≃ ω) (p : CrossedCubes α x ι N) :
    crossedCubePlace f (crossedCubePlace e p) = crossedCubePlace
      (((Equiv.sumAssoc ι κ ρ).symm.trans (Equiv.sumCongr e (Equiv.refl ρ))).trans f) p := by
  refine GenLoop.ext _ _ fun u => ?_
  change crossedPlace x f (crossedPlace x e (p u)) = crossedPlace x _ (p u)
  induction p u using Quotient.inductionOn with
  | _ y =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    apply Prod.ext
    · funext i
      simp only [crossedPlacePositioned, crossedPlaceWith, Function.comp_apply,
        pair, Equiv.symm_trans, Equiv.trans_apply, Equiv.sumCongr_symm, Equiv.symm_symm]
      rcases i with i | i <;> rcases hi : f.symm i with j | j <;> simp [hi, interleave]
      all_goals rcases hj : e.symm j with k | k <;> simp [hj, interleave]
    · change TopK.relabel f (TopK.blockSum (TopK.relabel e (TopK.blockSum y.val.2
        (TopK.reference _ κ))) (TopK.reference _ ρ)) = TopK.relabel
          (((Equiv.sumAssoc ι κ ρ).symm.trans (Equiv.sumCongr e (Equiv.refl ρ))).trans f)
          (TopK.blockSum y.val.2 (TopK.reference _ (κ ⊕ ρ)))
      have hr := TopK.relabel_sum e (Equiv.refl ρ) (TopK.blockSum y.val.2 (TopK.reference _ κ))
        (TopK.reference _ ρ)
      rw [TopK.relabel_ref] at hr
      rw [← hr, ← TopK.relabel_assoc, TopK.blockSum_ref, TopK.relabel_trans, TopK.relabel_trans]
      rfl

private theorem place_empty {x : X} (p : CrossedCubes α x ι N) :
    crossedCubePlace (Equiv.sumEmpty ι Empty) p = p := by
  refine GenLoop.ext _ _ fun u => ?_
  change crossedPlace x _ (p u) = p u
  induction p u using Quotient.inductionOn with
  | _ y =>
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (Prod.ext (funext fun i => by cases i <;> rfl) (TopK.relabel_empty _ _))

private theorem place_reindexPad {x : X} (e : ι ⊕ κ ≃ τ) (d : ρ ≃ κ)
    (p : CrossedCubes α x ι N) :
    crossedCubePlace ((Equiv.sumCongr (Equiv.refl ι) d).trans e) p = crossedCubePlace e p := by
  refine GenLoop.ext _ _ fun u => ?_
  change crossedPlace x _ (p u) = crossedPlace x e (p u)
  induction p u using Quotient.inductionOn with
  | _ y =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    apply Prod.ext
    · funext i
      simp only [crossedPlacePositioned, crossedPlaceWith, Function.comp_apply,
        pair, Equiv.symm_trans, Equiv.trans_apply, Equiv.sumCongr_symm]
      rcases i with i | i <;> rcases hi : e.symm i with j | j <;> simp [hi, interleave]
    · change TopK.relabel ((Equiv.sumCongr (Equiv.refl ι) d).trans e)
        (TopK.blockSum y.val.2 (TopK.reference _ ρ)) =
        TopK.relabel e (TopK.blockSum y.val.2 (TopK.reference _ κ))
      rw [← TopK.relabel_trans, TopK.relabel_sum, TopK.relabel_ref, TopK.relabel_refl]

private theorem crossedPermuted {x : Proper.Simplex G} (e : ι ≃ ι) (p : CrossedCubes α x ι N) :
    GenLoop.Homotopic (crossedCubePlace (κ := ι) (Equiv.refl _) (crossedCubeReindex e p))
      (crossedCubePlace (κ := ι) (Equiv.refl _) p) := by
  let d := Equiv.sumCongr (Equiv.refl ι) e
  have h := post_congr (reindexProjection d) (reindexProjection_continuous d)
    (reindexProjection_base x d) (crossedInterchange p)
  change GenLoop.Homotopic (crossedCubeReindex d (crossedCubePlace (κ := ι) (Equiv.refl _) p))
    (crossedCubeReindex d (crossedCubePlace (Equiv.sumComm ι ι) p)) at h
  rw [reindex_place, reindex_place] at h
  rw [show (Equiv.refl _).trans d = d from rfl,
    ← show d.trans (Equiv.refl _) = d from rfl, place_reindexPad] at h
  refine (crossedInterchange (crossedCubeReindex e p)).trans ?_
  rw [place_reindex]
  exact (show (Equiv.sumCongr e (Equiv.refl ι)).trans (Equiv.sumComm ι ι) =
    (Equiv.sumComm ι ι).trans d from Equiv.ext (fun i => by cases i <;> rfl)) ▸ h.symm

private theorem crossedSusp_place {x : X} (e : ι ⊕ κ ≃ τ) (p : CrossedCubes α x ι N) :
    crossedCubeSusp (crossedCubePlace e p) = crossedCubePlace
      ((distribute 𝕜 ι κ).symm.trans (nextEquiv 𝕜 e)) (crossedCubeSusp p) := by
  refine GenLoop.ext _ _ fun u => ?_
  let v := expand 1 fun k : B 𝕜 => u (Sum.inr k)
  change crossedUnpaddedBott v (crossedPlace x e (p fun k => u (Sum.inl k))) =
    crossedPlace x _ (crossedUnpaddedBott v (p fun k => u (Sum.inl k)))
  induction p (fun k => u (Sum.inl k)) using Quotient.inductionOn with
  | _ y =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    apply Prod.ext
    · funext i
      simp only [crossedPlacePositioned, crossedPlaceWith, crossedUnpaddedPositioned,
        Function.comp_apply, pair, Equiv.symm_trans, Equiv.trans_apply, Equiv.sumCongr_symm]
      rcases i with ⟨i,b⟩ | ⟨i,b⟩ <;> rcases i with i | i <;>
        rcases hi : e.symm i with j | j <;> simp [nextEquiv, distribute, pair, hi, interleave]
    · change TopK.bott v (TopK.relabel e (TopK.blockSum y.val.2 (TopK.reference _ κ))) =
        TopK.relabel ((distribute 𝕜 ι κ).symm.trans (nextEquiv 𝕜 e))
          (TopK.blockSum (TopK.bott v y.val.2) (TopK.reference _ (Next 𝕜 κ)))
      rw [TopK.bott_relabel, TopK.bott_sum, TopK.bott_ref, TopK.relabel_trans]

private theorem crossedSusp_hom {x : X} {p q : CrossedCubes α x ι N} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (crossedCubeSusp p) (crossedCubeSusp q) :=
  Strict.smash_hom (𝕜 := 𝕜) crossedUnpaddedBott continuous_crossedUnpaddedBott
    (crossedUnpaddedBott_base x) (crossedUnpaddedBott_outer x) h

private theorem crossedPlace_hom {x : X} (e : ι ⊕ κ ≃ τ) {p q : CrossedCubes α x ι N}
    (h : GenLoop.Homotopic p q) : GenLoop.Homotopic (crossedCubePlace e p) (crossedCubePlace e q) :=
  Spec.post_congr _ (continuous_crossedPlace x e) (crossedPlace_basepoint x e) h

private theorem crossedAdvance_hom {x : Proper.Simplex G} {j : ℤ} {a : ℕ}
    (p : (crossedSystem α x).Family j a) :
    GenLoop.Homotopic ((crossedSystem α x).advance p)
      (crossedCubePlace (Equiv.refl (Width 𝕜 (a + 1))) (crossedCubeSusp p)) := by
  have he : (crossedSystem α x).advance p =
      crossedLabelCube (Equiv.refl (Width 𝕜 (a + 1))) continuous_labels (crossedCubeSusp p) := by
    refine GenLoop.ext _ _ fun u => ?_
    let v := expand 1 fun k : B 𝕜 => u (Sum.inr k)
    change crossedBott v (p fun k => u (Sum.inl k)) =
      placeLabels (Equiv.refl _) (fun r => r.val.1) (crossedUnpaddedBott v (p fun k => u (Sum.inl k)))
    induction p (fun k => u (Sum.inl k)) using Quotient.inductionOn with
    | _ y =>
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      apply Prod.ext
      · funext i
        rcases i with (i | i) | (i | i) <;> rfl
      · change TopK.blockSum (TopK.bott v y.val.2) (TopK.reference _ (Next 𝕜 (Width 𝕜 a))) =
          TopK.relabel (Equiv.refl _) (TopK.blockSum (TopK.bott v y.val.2) (TopK.reference _ _))
        exact (TopK.relabel_refl _).symm
  rw [he]
  exact crossedPlaceLabel_hom (Equiv.refl _) continuous_labels (crossedCubeSusp p)

inductive CrossedExpands {x : X} (p : CrossedCubes α x ι N) (q : CrossedCubes α x κ N) : Prop
  | mk {τ : Type} [Fintype τ] [DecidableEq τ] (e : ι ⊕ τ ≃ κ) (he : crossedCubePlace e p = q)

namespace CrossedExpands

variable {x : X} {p : CrossedCubes α x ι N} {q : CrossedCubes α x κ N}
  {r : CrossedCubes α x τ N}

theorem refl (p : CrossedCubes α x ι N) : CrossedExpands p p := ⟨_, place_empty p⟩

theorem trans (hp : CrossedExpands p q) (hq : CrossedExpands q r) : CrossedExpands p r := by
  obtain ⟨e, rfl⟩ := hp
  obtain ⟨f, rfl⟩ := hq
  exact ⟨_, (place_twice e f p).symm⟩

theorem size (h : CrossedExpands p q) : Fintype.card ι ≤ Fintype.card κ := by
  obtain ⟨e, -⟩ := h
  rw [← Fintype.card_congr e, Fintype.card_sum]
  exact Nat.le_add_right _ _

theorem suspend (h : CrossedExpands p q) : CrossedExpands (crossedCubeSusp p) (crossedCubeSusp q) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨_, (crossedSusp_place e p).symm⟩

end CrossedExpands

private theorem crossedExpands_padded {x : Proper.Simplex G} {p : CrossedCubes α x ι N}
    {q r : CrossedCubes α x κ N} (hp : CrossedExpands p q) (hr : CrossedExpands p r) :
    GenLoop.Homotopic (crossedCubePlace (κ := κ) (Equiv.refl _) q)
      (crossedCubePlace (κ := κ) (Equiv.refl _) r) := by
  obtain ⟨e, rfl⟩ := hp
  obtain ⟨f, rfl⟩ := hr
  rename_i ρ _ _ τ _ _
  have he := Fintype.card_congr e
  have hf := Fintype.card_congr f
  rw [Fintype.card_sum] at he hf
  let d := Fintype.equivOfCardEq (show Fintype.card ρ = Fintype.card τ by omega)
  let E := (e.symm.trans (Equiv.sumCongr (Equiv.refl ι) d)).trans f
  have hE : crossedCubeReindex E (crossedCubePlace e p) = crossedCubePlace f p := by
    rw [reindex_place]
    have h : e.trans E = (Equiv.sumCongr (Equiv.refl ι) d).trans f := Equiv.ext fun i => by
      simp [E]
    rw [h, place_reindexPad]
  rw [← hE]
  exact (crossedPermuted E (crossedCubePlace e p)).symm

section Class

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] {x : Proper.Simplex G} {j : ℤ}

def crossedClassOf {a : ℕ} (p : (crossedSystem α x).Family j a) : (crossedSystem α x).Limit j :=
  AddCommGroup.DirectLimit.of _ _ a ((crossedSystem α x).element p)

theorem crossedClassOf_hom {a : ℕ} {p q : (crossedSystem α x).Family j a}
    (h : GenLoop.Homotopic p q) : crossedClassOf p = crossedClassOf q :=
  congrArg (AddCommGroup.DirectLimit.of _ _ a) (congrArg Additive.ofMul (Quotient.sound h))

theorem crossedClassOf_advance {a : ℕ} (p : (crossedSystem α x).Family j a) :
    crossedClassOf ((crossedSystem α x).advance p) = crossedClassOf p := by
  let S := crossedSystem α x
  have h := S.transition_element (j := j) (Nat.le_succ a) p
  have hs : S.later (Nat.le_succ a) p = S.advance p := by
    unfold BottSystem.later
    rw [Nat.leRec_succ _ _ le_rfl, Nat.leRec_self]
  rw [hs] at h
  change AddCommGroup.DirectLimit.of _ _ (a + 1) (S.element (S.advance p)) = _
  rw [← h]
  exact AddCommGroup.DirectLimit.of_f _ _

private theorem crossedClassOf_common {a : ℕ} {p : CrossedCubes α x ι (axis 𝕜 j (a+1))}
    {q r : (crossedSystem α x).Family j a} (hq : CrossedExpands p q) (hr : CrossedExpands p r) :
    crossedClassOf q = crossedClassOf r := by
  rw [← crossedClassOf_advance q, ← crossedClassOf_advance r]
  exact crossedClassOf_hom <| (crossedAdvance_hom q).trans <|
    (crossedExpands_padded hq.suspend hr.suspend).trans (crossedAdvance_hom r).symm

def crossedSmallClass (a : ℕ) (p : CrossedCubes α x ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ Fintype.card (Width 𝕜 a)) : (crossedSystem α x).Limit j :=
  crossedClassOf (crossedCubePlace (fit h) p)

private theorem crossedSmallClass_read {a : ℕ} {p : CrossedCubes α x ι (axis 𝕜 j (a+1))}
    {q : (crossedSystem α x).Family j a} (hq : CrossedExpands p q)
    (hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 a)) : crossedSmallClass a p hp = crossedClassOf q :=
  crossedClassOf_common ⟨fit hp, rfl⟩ hq

private theorem crossedSmallClass_step (a : ℕ) (p : CrossedCubes α x ι (axis 𝕜 j (a+1)))
    (hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 a))
    (hq : Fintype.card (Next 𝕜 ι) ≤ Fintype.card (Width 𝕜 (a+1))) :
    crossedSmallClass (a+1) (crossedCubeSusp p) hq = crossedSmallClass a p hp := by
  let q : (crossedSystem α x).Family j a := crossedCubePlace (fit hp) p
  let r : (crossedSystem α x).Family j (a+1) := crossedCubePlace (Equiv.refl _) (crossedCubeSusp q)
  have h : CrossedExpands p q := ⟨fit hp, rfl⟩
  have hr : CrossedExpands (crossedCubeSusp p) r := h.suspend.trans ⟨Equiv.refl _, rfl⟩
  exact (crossedSmallClass_read hr hq).trans <|
    (crossedClassOf_hom (crossedAdvance_hom q).symm).trans (crossedClassOf_advance q)

def crossedDelayedClass : ∀ (k a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι],
    CrossedCubes α x ι (axis 𝕜 j (a+1)) →
    Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a) → (crossedSystem α x).Limit j
  | 0, a, _, _, _, p, h => crossedSmallClass a p (by simpa using h)
  | k+1, a, _, _, _, p, h => crossedDelayedClass k (a+1) (crossedCubeSusp p) (bound_step h)

private theorem crossedDelayedClass_succ (k a : ℕ) (p : CrossedCubes α x ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a))
    (h' : Fintype.card ι ≤ (k+2) * Fintype.card (Width 𝕜 a)) :
    crossedDelayedClass (k+1) a p h' = crossedDelayedClass k a p h := by
  induction k generalizing a ι with
  | zero =>
    simp only [crossedDelayedClass]
    exact crossedSmallClass_step a p (by simpa using h) (by simpa using bound_step (k := 0) h')
  | succ k ih => exact ih (a+1) (crossedCubeSusp p) (bound_step h) (bound_step h')

private theorem crossedDelayedClass_le {k l : ℕ} (hkl : k ≤ l) (a : ℕ)
    (p : CrossedCubes α x ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a))
    (h' : Fintype.card ι ≤ (l+1) * Fintype.card (Width 𝕜 a)) :
    crossedDelayedClass l a p h' = crossedDelayedClass k a p h := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    have h₁ := h.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hl))
    exact (crossedDelayedClass_succ l a p h₁ h').trans (ih h₁)

def crossedClassAt (a : ℕ) (p : CrossedCubes α x ι (axis 𝕜 j (a+1))) :
    (crossedSystem α x).Limit j :=
  crossedDelayedClass (Fintype.card ι) a p
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a)))

private theorem crossedClassAt_eq (k a : ℕ) (p : CrossedCubes α x ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a)) :
    crossedClassAt a p = crossedDelayedClass k a p h := by
  unfold crossedClassAt
  rcases le_total k (Fintype.card ι) with h' | h'
  · exact crossedDelayedClass_le h' a p _ _
  · exact (crossedDelayedClass_le h' a p _ _).symm

theorem crossedClassAt_now (a : ℕ) (p : CrossedCubes α x ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ Fintype.card (Width 𝕜 a)) :
    crossedClassAt a p = crossedClassOf (crossedCubePlace (fit h) p) := by
  rw [crossedClassAt_eq 0 a p (by simpa using h), crossedDelayedClass, crossedSmallClass]

theorem crossedClassAt_susp (a : ℕ) (p : CrossedCubes α x ι (axis 𝕜 j (a+1))) :
    crossedClassAt (a+1) (crossedCubeSusp p) = crossedClassAt a p := by
  have h : Fintype.card ι ≤ (Fintype.card ι + 2) * Fintype.card (Width 𝕜 a) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a))
  rw [crossedClassAt_eq (Fintype.card ι + 1) a p h, crossedDelayedClass]
  exact crossedClassAt_eq (Fintype.card ι) (a+1) (crossedCubeSusp p) _

theorem crossedClassAt_hom (a : ℕ) {p q : CrossedCubes α x ι (axis 𝕜 j (a+1))}
    (h : GenLoop.Homotopic p q) : crossedClassAt a p = crossedClassAt a q := by
  refine TopK.size_induction j a (fun a {ι} _ _ r =>
    ∀ p q : CrossedCubes α x ι (axis 𝕜 j (a+1)), GenLoop.Homotopic p q →
      crossedClassAt a p = crossedClassAt a q) ?_ ?_ (crossedImage p) p q h
  · intro a ι _ _ r hp p q h
    rw [crossedClassAt_now a p hp, crossedClassAt_now a q hp]
    exact crossedClassOf_hom (crossedPlace_hom (fit hp) h)
  · intro a ι _ _ r ih p q h
    rw [← crossedClassAt_susp a p, ← crossedClassAt_susp a q]
    exact ih (crossedCubeSusp p) (crossedCubeSusp q) (crossedSusp_hom h)

theorem crossedClassAt_expand (a : ℕ) {p : CrossedCubes α x ι (axis 𝕜 j (a+1))}
    {q : CrossedCubes α x κ (axis 𝕜 j (a+1))} (h : CrossedExpands p q) :
    crossedClassAt a p = crossedClassAt a q := by
  refine TopK.size_induction j a (fun a {κ} _ _ r =>
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : CrossedCubes α x ι (axis 𝕜 j (a+1)))
      (q : CrossedCubes α x κ (axis 𝕜 j (a+1))), CrossedExpands p q →
      crossedClassAt a p = crossedClassAt a q) ?_ ?_ (crossedImage q) p q h
  · intro a κ _ _ r hq ι _ _ p q h
    rw [crossedClassAt_now a p (h.size.trans hq), crossedClassAt_now a q hq]
    exact crossedClassOf_common ⟨fit (h.size.trans hq), rfl⟩ (h.trans ⟨fit hq, rfl⟩)
  · intro a κ _ _ r ih ι _ _ p q h
    rw [← crossedClassAt_susp a p, ← crossedClassAt_susp a q]
    exact ih (crossedCubeSusp p) (crossedCubeSusp q) h.suspend

theorem crossedClassAt_place (a : ℕ) (e : ι ⊕ κ ≃ τ) (p : CrossedCubes α x ι (axis 𝕜 j (a+1))) :
    crossedClassAt a (crossedCubePlace e p) = crossedClassAt a p :=
  (crossedClassAt_expand a ⟨e, rfl⟩).symm

theorem crossedClassAt_family (a : ℕ) (p : (crossedSystem α x).Family j a) :
    crossedClassAt a p = crossedClassOf p := by
  rw [crossedClassAt_now a p le_rfl]
  exact crossedSmallClass_read (CrossedExpands.refl p) le_rfl

theorem crossedClassAt_const (a : ℕ) :
    crossedClassAt a (GenLoop.const : CrossedCubes α x ι (axis 𝕜 j (a+1))) = 0 := by
  refine TopK.size_induction j a (fun a {ι} _ _ (_ : TopK.Cubes (CrossedProduct α) ι _) =>
    crossedClassAt a (GenLoop.const : CrossedCubes α x ι (axis 𝕜 j (a+1))) = 0) ?_ ?_
    (crossedImage (GenLoop.const : CrossedCubes α x ι (axis 𝕜 j (a+1))))
  · intro a ι _ _ p h
    rw [crossedClassAt_now a _ h]
    have hconst : crossedCubePlace (fit h) (GenLoop.const : CrossedCubes α x ι (axis 𝕜 j (a+1))) =
        GenLoop.const := GenLoop.ext _ _ fun _ => crossedPlace_basepoint x (fit h)
    rw [hconst]
    exact (AddCommGroup.DirectLimit.of _ _ a).map_zero
  · intro a ι _ _ p ih
    rw [← crossedClassAt_susp a (GenLoop.const : CrossedCubes α x ι (axis 𝕜 j (a+1)))]
    have hconst : crossedCubeSusp (GenLoop.const : CrossedCubes α x ι (axis 𝕜 j (a+1))) =
        GenLoop.const := GenLoop.ext _ _ fun _ => crossedUnpaddedBott_base x _
    rw [hconst]
    exact ih

theorem evaluate_crossedClassAt (a : ℕ) (p : CrossedCubes α x ι (axis 𝕜 j (a+1))) :
    (crossedSystem α x).evaluate j (crossedClassAt a p) = TopK.classAt a (crossedImage p) := by
  refine TopK.size_induction j a (fun a {ι} _ _ (z : TopK.Cubes (CrossedProduct α) ι _) =>
    ∀ p : CrossedCubes α x ι (axis 𝕜 j (a+1)), crossedImage p = z →
      (crossedSystem α x).evaluate j (crossedClassAt a p) = TopK.classAt a z) ?_ ?_ (crossedImage p) p rfl
  · intro a ι _ _ z hp p h
    rw [crossedClassAt_now a p hp, TopK.classAt_now a z hp]
    let S := crossedSystem α x
    let q : S.Family j a := crossedCubePlace (fit hp) p
    change S.evaluate j (AddCommGroup.DirectLimit.of _ _ a (S.element q)) = _
    rw [BottSystem.evaluate, AddCommGroup.DirectLimit.map_apply_of]
    change TopK.classOf (crossedImage (crossedCubePlace (fit hp) p)) = _
    rw [crossedImage_place, h]
  · intro a ι _ _ z ih p h
    rw [← crossedClassAt_susp a p, ← TopK.classAt_susp a z]
    exact ih (crossedCubeSusp p) ((crossedImage_susp p).trans (congrArg _ h))

end Class
end Bost.CoefficientAssembly
