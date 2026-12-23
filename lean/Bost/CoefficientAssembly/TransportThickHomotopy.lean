module

public import Bost.CoefficientAssembly.TransportThickCellAppend

@[expose] public section

noncomputable section
open scoped Classical Topology unitInterval
open Set Bost.CoefficientAssembly

namespace Bost.CrossedProduct.TransportThickNerve

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}
  {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  (f : C(Z, Realization α (Proper.Simplex G))) (b : Proper.Simplex G)

def moveRepresentative (t : I) (z : Z) (p : Pieces α (Proper.Simplex G)) :
    Realization α (Proper.Simplex G) :=
  if h : f z = realize p then
    cellAppendPoint f (ContinuousMap.const Unit z) (ContinuousMap.const Unit p.2.2) (fun _ => h) b t ()
  else f z

theorem moveRepresentative_rel (t : I) (z : Z) {p q : Pieces α (Proper.Simplex G)}
    (h : Rel α (Proper.Simplex G) p q) :
    moveRepresentative f b t z p = moveRepresentative f b t z q := by
  cases h with
  | face g p w =>
    have hw := face_realize g p w
    by_cases H : f z = realize ⟨_,_,p,pushWeights g w⟩
    · rw [moveRepresentative, dite_eq_left (H.trans hw.symm), moveRepresentative, dite_eq_left H]
      exact cellAppendPoint_face f (ContinuousMap.const Unit z) b g (ContinuousMap.const Unit p)
        (ContinuousMap.const Unit w) (fun _ => H) t ()
    · have h' : ¬ f z = realize ⟨_,_,p.precomp g,w⟩ := fun he => H (he.trans hw)
      rw [moveRepresentative, dite_eq_right h', moveRepresentative, dite_eq_right H]

def move (t : I) (z : Z) (p : Realization α (Proper.Simplex G)) : Realization α (Proper.Simplex G) :=
  Quot.liftOn p (moveRepresentative f b t z) (fun _ _ => moveRepresentative_rel f b t z)

theorem move_cell {Y : Type*} [TopologicalSpace Y] {q : ℕ} {n : Fin (q+1) → ℕ}
    (e : C(Y,Z)) (p : C(Y, Cell n α (Proper.Simplex G)))
    (h : ∀ y, f (e y) = realize ⟨q,n,p y⟩) (t : I) (y : Y) :
    move f b t (e y) (f (e y)) = cellAppendPoint f e p h b t y := by
  change Quot.liftOn (f (e y)) _ _ = _
  rw [h y]
  change moveRepresentative f b t (e y) ⟨q,n,p y⟩ = _
  rw [moveRepresentative, dite_eq_left (h y)]
  rfl

structure ClosedCellLifts {J : Type} (f : C(Z, Realization α (Proper.Simplex G))) where
  closedCell : J → Set Z
  isClosed_cell : ∀ j, IsClosed (closedCell j)
  cover : ⋃ j, closedCell j = univ
  degree : J → ℕ
  size : ∀ j, Fin (degree j + 1) → ℕ
  lift : ∀ j, C(closedCell j, Cell (size j) α (Proper.Simplex G))
  represents : ∀ j (z : closedCell j), f z.val = realize ⟨degree j, size j, lift j z⟩

variable {J : Type} [instJ : Fintype J] (L : ClosedCellLifts (J := J) f)

include L instJ in
theorem continuous_move_lifted :
    Continuous fun w : I × Z => move f b w.1 w.2 (f w.2) := by
  let U (j : J) : Set (I × Z) := Prod.snd ⁻¹' L.closedCell j
  have hU (j : J) : IsClosed (U j) := (L.isClosed_cell j).preimage continuous_snd
  have hc (j : J) : ContinuousOn (fun w : I × Z => move f b w.1 w.2 (f w.2)) (U j) := by
    let e : C(L.closedCell j,Z) := ⟨Subtype.val, continuous_subtype_val⟩
    have hp : Continuous fun w : U j => (w.val.1, (⟨w.val.2,w.property⟩ : L.closedCell j)) :=
      continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((continuous_cellAppendPoint f e (L.lift j) (L.represents j) b).comp hp).congr fun w =>
      (move_cell f b e (L.lift j) (L.represents j) w.val.1 ⟨w.val.2,w.property⟩).symm
  refine continuous_iff_isClosed.mpr fun T hT => ?_
  have he : (fun w : I × Z => move f b w.1 w.2 (f w.2)) ⁻¹' T =
      ⋃ j, U j ∩ (fun w : I × Z => move f b w.1 w.2 (f w.2)) ⁻¹' T := by
    ext w
    constructor
    · intro hw
      have hh : w.2 ∈ ⋃ j, L.closedCell j := by rw [L.cover]; trivial
      obtain ⟨j,hj⟩ := mem_iUnion.mp hh
      exact mem_iUnion.mpr ⟨j,hj,hw⟩
    · intro hw
      obtain ⟨j,hj⟩ := mem_iUnion.mp hw
      exact hj.2
  rw [he]
  exact isClosed_iUnion_of_finite fun j => (hc j).preimage_isClosed_of_isClosed (hU j) hT

def moveHomotopy : f.Homotopy
    ⟨fun z => vertex (gluedNumbered f b z), (continuous_vertex _).comp (gluedNumbered f b).continuous⟩ where
  toFun w := move f b w.1 w.2 (f w.2)
  continuous_toFun := continuous_move_lifted f b L
  map_zero_left z := by
    have hz : z ∈ ⋃ j, L.closedCell j := by rw [L.cover]; trivial
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    let e : C(L.closedCell j,Z) := ⟨Subtype.val, continuous_subtype_val⟩
    exact (move_cell f b e (L.lift j) (L.represents j) 0 ⟨z,hj⟩).trans (cellAppendPoint_zero ..)
  map_one_left z := by
    have hz : z ∈ ⋃ j, L.closedCell j := by rw [L.cover]; trivial
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    let e : C(L.closedCell j,Z) := ⟨Subtype.val, continuous_subtype_val⟩
    exact (move_cell f b e (L.lift j) (L.represents j) 1 ⟨z,hj⟩).trans (cellAppendPoint_one ..)

end Bost.CrossedProduct.TransportThickNerve
