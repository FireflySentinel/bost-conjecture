module

public import Bost.CoefficientAssembly.TransportThickProjection

@[expose] public section

noncomputable section
open scoped Classical Topology
open Bost.CoefficientAssembly

namespace Bost.CrossedProduct.TransportThickNerve

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}
  {Z Y : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [TopologicalSpace Y]
  {q : ℕ} {n : Fin (q+1) → ℕ}
  (f : C(Z, Realization α (Proper.Simplex G))) (e : C(Y,Z))
  (c : C(Y, Cell n α (Proper.Simplex G))) (hc : ∀ y, f (e y) = realize ⟨q,n,c y⟩)

def covered {y : Y} {t : ℝ} {k : ℕ} (h : f (e y) ∈ chart α (Proper.Simplex G) t k) :
    {i : Fin (q+1) // n i = k ∧ Hits (⟨q,n,c y⟩ : Pieces α (Proper.Simplex G)) t i} :=
  ⟨((mem_chart_realize (⟨q,n,c y⟩ : Pieces α (Proper.Simplex G)) t k).mp (hc y ▸ h)).choose,
    ((mem_chart_realize (⟨q,n,c y⟩ : Pieces α (Proper.Simplex G)) t k).mp (hc y ▸ h)).choose_spec⟩

def cellVertex (j : Fin (q+1)) : C(Y, CrossedPositioned α (Proper.Simplex G) (Fin (n j))) :=
  ⟨fun y => vertexAt (c y).1 j, (continuous_piece_vertex j).comp c.continuous⟩

def toLocal (t : ℝ) (k : ℕ) (j : Fin (q+1)) (y : Y) :
    Matrix (Fin k) (Fin (n j)) (CrossedProduct α) :=
  if h : f (e y) ∈ chart α (Proper.Simplex G) t k then
    let i := covered f e c hc h
    ((c y).1.val.2.val i.val j).submatrix (Fin.cast i.property.1.symm) id
  else 0

def fromLocal (t : ℝ) (k : ℕ) (j : Fin (q+1)) (y : Y) :
    Matrix (Fin (n j)) (Fin k) (CrossedProduct α) :=
  if h : f (e y) ∈ chart α (Proper.Simplex G) t k then
    let i := covered f e c hc h
    ((c y).1.val.2.val j i.val).submatrix id (Fin.cast i.property.1.symm)
  else 0

theorem toLocal_at (t : ℝ) (k : ℕ) (j : Fin (q+1)) (y : Y)
    (h : f (e y) ∈ chart α (Proper.Simplex G) t k) (i : Fin (q+1)) (hi : n i = k)
    (hHit : Hits (⟨q,n,c y⟩ : Pieces α (Proper.Simplex G)) t i) :
    toLocal f e c hc t k j y = ((c y).1.val.2.val i j).submatrix (Fin.cast hi.symm) id := by
  unfold toLocal
  rw [dite_eq_left h]
  let v := covered f e c hc h
  have hv : v.val = i := hits_unique _ t v.property.2 hHit
  subst i
  rfl

theorem fromLocal_at (t : ℝ) (k : ℕ) (j : Fin (q+1)) (y : Y)
    (h : f (e y) ∈ chart α (Proper.Simplex G) t k) (i : Fin (q+1)) (hi : n i = k)
    (hHit : Hits (⟨q,n,c y⟩ : Pieces α (Proper.Simplex G)) t i) :
    fromLocal f e c hc t k j y = ((c y).1.val.2.val j i).submatrix id (Fin.cast hi.symm) := by
  unfold fromLocal
  rw [dite_eq_left h]
  let v := covered f e c hc h
  have hv : v.val = i := hits_unique _ t v.property.2 hHit
  subst i
  rfl

theorem continuousOn_toLocal (t : ℝ) (k : ℕ) (j : Fin (q+1)) :
    ContinuousOn (toLocal f e c hc t k j) ((f ∘ e) ⁻¹' chart α (Proper.Simplex G) t k) := by
  intro y hy
  let i := covered f e c hc hy
  have hU := (isOpen_cell_hits (α := α) (X := Proper.Simplex G) (n := n) t i.val).preimage c.continuous
  have hV := (isOpen_chart (α := α) (X := Proper.Simplex G) t k).preimage (f.continuous.comp e.continuous)
  let a : Y → Matrix (Fin k) (Fin (n j)) (CrossedProduct α) :=
    fun x => ((c x).1.val.2.val i.val j).submatrix (Fin.cast i.property.1.symm) id
  have hm : Continuous fun x : Y => (c x).1.val.2.val i.val j :=
    (continuous_apply j).comp ((continuous_apply i.val).comp c.continuous.fst.subtype_val.snd.subtype_val)
  have hv : Continuous a := continuous_matrix fun r s => hm.matrix_elem (Fin.cast i.property.1.symm r) s
  apply ContinuousAt.continuousWithinAt
  refine hv.continuousAt.congr ?_
  filter_upwards [hU.mem_nhds i.property.2, hV.mem_nhds hy] with x hx hw
  exact (toLocal_at f e c hc t k j x hw i.val i.property.1 hx).symm

theorem continuousOn_fromLocal (t : ℝ) (k : ℕ) (j : Fin (q+1)) :
    ContinuousOn (fromLocal f e c hc t k j) ((f ∘ e) ⁻¹' chart α (Proper.Simplex G) t k) := by
  intro y hy
  let i := covered f e c hc hy
  have hU := (isOpen_cell_hits (α := α) (X := Proper.Simplex G) (n := n) t i.val).preimage c.continuous
  have hV := (isOpen_chart (α := α) (X := Proper.Simplex G) t k).preimage (f.continuous.comp e.continuous)
  let a : Y → Matrix (Fin (n j)) (Fin k) (CrossedProduct α) :=
    fun x => ((c x).1.val.2.val j i.val).submatrix id (Fin.cast i.property.1.symm)
  have hm : Continuous fun x : Y => (c x).1.val.2.val j i.val :=
    (continuous_apply i.val).comp ((continuous_apply j).comp c.continuous.fst.subtype_val.snd.subtype_val)
  have hv : Continuous a := continuous_matrix fun r s => hm.matrix_elem r (Fin.cast i.property.1.symm s)
  apply ContinuousAt.continuousWithinAt
  refine hv.continuousAt.congr ?_
  filter_upwards [hU.mem_nhds i.property.2, hV.mem_nhds hy] with x hx hw
  exact (fromLocal_at f e c hc t k j x hw i.val i.property.1 hx).symm

def cellComparison (b : Proper.Simplex G) (j : Fin (q+1)) :
    (projectionCharts f b).Comparison e (cellVertex c j) where
  toChart i := toLocal f e c hc i.val.1 i.val.2 j
  fromChart i := fromLocal f e c hc i.val.1 i.val.2 j
  continuous_toChart i := continuousOn_toLocal f e c hc i.val.1 i.val.2 j
  continuous_fromChart i := continuousOn_fromLocal f e c hc i.val.1 i.val.2 j
  to_positions i y hi a d g hg := by
    let k := covered f e c hc hi
    let r : Pieces α (Proper.Simplex G) := ⟨q,n,c y⟩
    change (chartVertex i.val.1 i.val.2 _ (f (e y))).val.1 a = g • r.2.2.1.val.1 ⟨j,d⟩
    rw [hc y, chartVertex_of_hit_cast r k.property.2 k.property.1]
    change toLocal f e c hc i.val.1 i.val.2 j y a d g ≠ 0 at hg
    rw [toLocal_at f e c hc i.val.1 i.val.2 j y hi k.val k.property.1 k.property.2] at hg
    exact r.2.2.1.property ⟨k.val, Fin.cast k.property.1.symm a⟩ g ⟨j,d⟩ hg
  from_positions i y hi a d g hg := by
    let k := covered f e c hc hi
    let r : Pieces α (Proper.Simplex G) := ⟨q,n,c y⟩
    change r.2.2.1.val.1 ⟨j,a⟩ = g • (chartVertex i.val.1 i.val.2 _ (f (e y))).val.1 d
    rw [hc y, chartVertex_of_hit_cast r k.property.2 k.property.1]
    change fromLocal f e c hc i.val.1 i.val.2 j y a d g ≠ 0 at hg
    rw [fromLocal_at f e c hc i.val.1 i.val.2 j y hi k.val k.property.1 k.property.2] at hg
    exact r.2.2.1.property ⟨j,a⟩ g ⟨k.val, Fin.cast k.property.1.symm d⟩ hg
  to_corner i y hi := by
    let k := covered f e c hc hi
    let B := (c y).1.val.2
    change toLocal f e c hc i.val.1 i.val.2 j y * B.val j j = toLocal f e c hc i.val.1 i.val.2 j y
    rw [toLocal_at f e c hc i.val.1 i.val.2 j y hi k.val k.property.1 k.property.2]
    exact Matrix.ext fun a d => congrFun (congrFun (B.property k.val j j) (Fin.cast k.property.1.symm a)) d
  from_corner i y hi := by
    let k := covered f e c hc hi
    let B := (c y).1.val.2
    change B.val j j * fromLocal f e c hc i.val.1 i.val.2 j y = fromLocal f e c hc i.val.1 i.val.2 j y
    rw [fromLocal_at f e c hc i.val.1 i.val.2 j y hi k.val k.property.1 k.property.2]
    exact Matrix.ext fun a d => congrFun (congrFun (B.property j j k.val) a) (Fin.cast k.property.1.symm d)
  to_from i l y hi hl := by
    let k := covered f e c hc hi
    let k' := covered f e c hc hl
    let r : Pieces α (Proper.Simplex G) := ⟨q,n,c y⟩
    change toLocal f e c hc i.val.1 i.val.2 j y * fromLocal f e c hc l.val.1 l.val.2 j y =
      chartArrow α i.val.1 l.val.1 i.val.2 l.val.2 (f (e y))
    rw [toLocal_at f e c hc i.val.1 i.val.2 j y hi k.val k.property.1 k.property.2,
      fromLocal_at f e c hc l.val.1 l.val.2 j y hl k'.val k'.property.1 k'.property.2, hc y,
      chartArrow_of_hit_cast r k.property.2 k'.property.2 k.property.1 k'.property.1]
    exact Matrix.ext fun a d => congrFun (congrFun (r.2.2.1.val.2.property k.val j k'.val)
      (Fin.cast k.property.1.symm a)) (Fin.cast k'.property.1.symm d)
  from_to i y hi := by
    let k := covered f e c hc hi
    let B := (c y).1.val.2
    change fromLocal f e c hc i.val.1 i.val.2 j y * toLocal f e c hc i.val.1 i.val.2 j y = B.val j j
    rw [fromLocal_at f e c hc i.val.1 i.val.2 j y hi k.val k.property.1 k.property.2,
      toLocal_at f e c hc i.val.1 i.val.2 j y hi k.val k.property.1 k.property.2]
    exact (Matrix.submatrix_mul (B.val j k.val) (B.val k.val j) id
      (Fin.cast k.property.1.symm) id (finCongr k.property.1.symm).bijective).symm.trans
      (congrArg (fun a => a.submatrix id id) (B.property j k.val j))

def cellVertexIso (b : Proper.Simplex G) (j : Fin (q+1)) :=
  ProjectionCharts.Comparison.isoGlued (projectionCharts f b) b e (cellVertex c j) (cellComparison f e c hc b j)

theorem cellVertexIso_transition (b : Proper.Simplex G) (i j : Fin (q+1)) (y : Y) :
    (cellVertexIso f e c hc b i).hom y * (c y).1.val.2.val i j = (cellVertexIso f e c hc b j).hom y := by
  let P := projectionCharts f b
  let B := (c y).1.val.2
  change (P.data (e y)).columnAlong (fun a => toLocal f e c hc a.val.1 a.val.2 i y) * B.val i j =
    (P.data (e y)).columnAlong (fun a => toLocal f e c hc a.val.1 a.val.2 j y)
  apply (P.data (e y)).columnAlong_comp
  intro a ha
  have h := P.weight_chart a ha
  let k := covered f e c hc h
  rw [toLocal_at f e c hc a.val.1 a.val.2 i y h k.val k.property.1 k.property.2,
    toLocal_at f e c hc a.val.1 a.val.2 j y h k.val k.property.1 k.property.2]
  exact Matrix.ext fun r s => congrFun (congrFun (B.property k.val i j) (Fin.cast k.property.1.symm r)) s

theorem cellVertexIso_restrict {r : ℕ} (g : Fin (r+1) ↪o Fin (q+1))
    (d : C(Y, Cell (n ∘ g) α (Proper.Simplex G))) (hd : ∀ y, f (e y) = realize ⟨r,n ∘ g,d y⟩)
    (b : Proper.Simplex G) (y : Y) (j : Fin (r+1))
    (hP : (d y).1 = (c y).1.precomp g) (hW : (c y).2 = pushWeights g (d y).2) :
    (cellVertexIso f e d hd b j).hom y = (cellVertexIso f e c hc b (g j)).hom y := by
  let P := projectionCharts f b
  apply Matrix.ext
  rintro ⟨i,a⟩ u
  let t := i.val.1
  let m := i.val.2
  change P.weight i (e y) • toLocal f e d hd t m j y a u =
    P.weight i (e y) • toLocal f e c hc t m (g j) y a u
  by_cases hw : P.weight i (e y) = 0
  · rw [hw, zero_smul, zero_smul]
  have h := P.weight_chart i hw
  let k := covered f e d hd h
  have lo : Hits (⟨r,n ∘ g,(c y).1.precomp g,(d y).2⟩ : Pieces α (Proper.Simplex G)) t k.val := by
    rw [← hP]
    exact k.property.2
  have hi : Hits (⟨q,n,c y⟩ : Pieces α (Proper.Simplex G)) t (g k.val) := by
    have hv := (hits_push g (c y).1 (d y).2 t k.val).mpr lo
    exact Eq.mpr (congrArg (fun z : Weights q => Hits
      (⟨q,n,(c y).1,z⟩ : Pieces α (Proper.Simplex G)) t (g k.val)) hW) hv
  rw [toLocal_at f e d hd t m j y h k.val k.property.1 k.property.2,
    toLocal_at f e c hc t m (g j) y h (g k.val) k.property.1 hi]
  exact congrArg (fun W : NerveCoordinates (Proper.Simplex G) (n ∘ g) α =>
    P.weight i (e y) • W.val.2.val k.val j (Fin.cast k.property.1.symm a) u) hP

end Bost.CrossedProduct.TransportThickNerve
