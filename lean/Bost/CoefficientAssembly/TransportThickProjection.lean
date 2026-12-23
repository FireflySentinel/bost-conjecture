module

public import Bost.CoefficientAssembly.TransportThickNerve
public import Bost.CoefficientAssembly.TransportProjectionCharts

@[expose] public section

noncomputable section
open scoped Classical Topology
open Set Matrix
open Bost.CoefficientAssembly

namespace Bost.CrossedProduct.TransportThickNerve

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}
  {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  (f : C(Z, Realization α (Proper.Simplex G)))

theorem compact_charts :
    ∃ S : Finset (ℝ × ℕ), (⋃ i : S, f ⁻¹' chart α (Proper.Simplex G) i.val.1 i.val.2) = univ := by
  have hcover : (Set.univ : Set Z) ⊆ ⋃ i : ℝ × ℕ, f ⁻¹' chart α (Proper.Simplex G) i.1 i.2 := by
    intro z _
    have hm : f z ∈ ⋃ i : ℝ × ℕ, chart α (Proper.Simplex G) i.1 i.2 := by
      rw [cover_charts]
      exact mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun i : ℝ × ℕ => f ⁻¹' chart α (Proper.Simplex G) i.1 i.2)
    (fun i => (isOpen_chart (α := α) (X := Proper.Simplex G) i.1 i.2).preimage f.continuous) hcover
  refine ⟨S, Set.eq_univ_of_forall fun z => ?_⟩
  have hz := hS (mem_univ z)
  simpa only [mem_iUnion, Subtype.exists, exists_prop] using hz

def defaultVertex (b : Proper.Simplex G) (m : ℕ) :
    CrossedPositioned α (Proper.Simplex G) (Fin m) :=
  ⟨(fun _ => b, ⟨0, Matrix.zero_mul _⟩), (mem_crossedEndomorphisms _ _).2
    (fun _ _ _ hz => (hz rfl).elim)⟩

def chartIndex : Finset (ℝ × ℕ) := (compact_charts f).choose

def projectionCharts (b : Proper.Simplex G) :
    ProjectionCharts α Z (fun i : chartIndex f => Fin i.val.2) where
  chart i := f ⁻¹' chart α (Proper.Simplex G) i.val.1 i.val.2
  isOpen_chart i := (isOpen_chart _ _).preimage f.continuous
  cover := (compact_charts f).choose_spec
  position i z := (chartVertex i.val.1 i.val.2 (defaultVertex b _) (f z)).val.1
  continuous_position i := continuous_fst.comp_continuousOn
    (continuous_subtype_val.comp_continuousOn ((continuousOn_chartVertex _ _ _).comp
      f.continuous.continuousOn (mapsTo_preimage _ _)))
  arrow i j z := chartArrow α i.val.1 j.val.1 i.val.2 j.val.2 (f z)
  continuous_arrow i j := (continuousOn_chartArrow _ _ _ _).comp f.continuous.continuousOn
    (fun _ h => h)
  compose _ _ _ _ hi hj hk := chartArrow_comp hi hj hk
  match_positions _ _ _ hi hj := chartArrow_matches hi hj _ _

def gluedFamily (b : Proper.Simplex G) :
    C(Z, CrossedPositioned α (Proper.Simplex G) (Σ i : chartIndex f, Fin i.val.2)) :=
  (projectionCharts f b).glued b

def toVertexSize {m : ℕ} (k : ℕ)
    (q : Matrix (Fin m) (Fin m) (CrossedProduct α)) : Matrix (Fin k) (Fin m) (CrossedProduct α) :=
  if h : k = m then q.submatrix (Fin.cast h) id else 0

def fromVertexSize {m : ℕ} (k : ℕ)
    (q : Matrix (Fin m) (Fin m) (CrossedProduct α)) : Matrix (Fin m) (Fin k) (CrossedProduct α) :=
  if h : k = m then q.submatrix id (Fin.cast h) else 0

theorem continuous_toVertexSize (k m : ℕ) :
    Continuous (toVertexSize (α := α) (m := m) k) := by
  change Continuous fun q : Matrix (Fin m) (Fin m) (CrossedProduct α) =>
    if h : k = m then q.submatrix (Fin.cast h) (id : Fin m → Fin m) else 0
  by_cases h : k = m
  · simp only [dite_eq_left h]
    exact continuous_matrix fun a b => continuous_id.matrix_elem (Fin.cast h a) b
  · simp only [dite_eq_right h]
    exact continuous_const

theorem continuous_fromVertexSize (k m : ℕ) :
    Continuous (fromVertexSize (α := α) (m := m) k) := by
  change Continuous fun q : Matrix (Fin m) (Fin m) (CrossedProduct α) =>
    if h : k = m then q.submatrix (id : Fin m → Fin m) (Fin.cast h) else 0
  by_cases h : k = m
  · simp only [dite_eq_left h]
    exact continuous_matrix fun a b => continuous_id.matrix_elem a (Fin.cast h b)
  · simp only [dite_eq_right h]
    exact continuous_const

variable {Y : Type*} [TopologicalSpace Y] {m : ℕ}
  (e : C(Y,Z)) (p : C(Y, CrossedPositioned α (Proper.Simplex G) (Fin m)))
  (he : ∀ y, f (e y) = vertex (p y))

include p he in
theorem vertex_index {t : ℝ} {k : ℕ} {y : Y}
    (h : f (e y) ∈ chart α (Proper.Simplex G) t k) : k = m :=
  ((mem_chart_vertex (p y) t).mp (he y ▸ h)).1.symm

def vertexComparison (b : Proper.Simplex G) : (projectionCharts f b).Comparison e p where
  toChart i y := toVertexSize i.val.2 (p y).val.2.val
  fromChart i y := fromVertexSize i.val.2 (p y).val.2.val
  continuous_toChart i := ((continuous_toVertexSize i.val.2 m).comp
    p.continuous.subtype_val.snd.subtype_val).continuousOn
  continuous_fromChart i := ((continuous_fromVertexSize i.val.2 m).comp
    p.continuous.subtype_val.snd.subtype_val).continuousOn
  to_positions i y hi a c g hg := by
    change f (e y) ∈ chart α (Proper.Simplex G) i.val.1 i.val.2 at hi
    have hk := vertex_index f e p he hi
    have hc := chartVertex_vertex_cast (p y) (defaultVertex b _) (he y ▸ hi) hk a
    change (chartVertex i.val.1 i.val.2 (defaultVertex b _) (f (e y))).val.1 a = _
    rw [he y, hc]
    apply (mem_crossedEndomorphisms _ _).1 (p y).property (Fin.cast hk a) c g
    simpa [toVertexSize, dite_eq_left hk] using hg
  from_positions i y hi a c g hg := by
    change f (e y) ∈ chart α (Proper.Simplex G) i.val.1 i.val.2 at hi
    have hk := vertex_index f e p he hi
    have hc := chartVertex_vertex_cast (p y) (defaultVertex b _) (he y ▸ hi) hk c
    change (p y).val.1 a = g • (chartVertex i.val.1 i.val.2 (defaultVertex b _) (f (e y))).val.1 c
    rw [he y, hc]
    apply (mem_crossedEndomorphisms _ _).1 (p y).property a (Fin.cast hk c) g
    simpa [fromVertexSize, dite_eq_left hk] using hg
  to_corner i y hi := by
    have hk := vertex_index f e p he hi
    simp only [toVertexSize, dite_eq_left hk]
    apply Matrix.ext
    intro a c
    exact congrFun (congrFun (p y).val.2.property (Fin.cast hk a)) c
  from_corner i y hi := by
    have hk := vertex_index f e p he hi
    simp only [fromVertexSize, dite_eq_left hk]
    apply Matrix.ext
    intro a c
    exact congrFun (congrFun (p y).val.2.property a) (Fin.cast hk c)
  to_from i j y hi hj := by
    change f (e y) ∈ chart α (Proper.Simplex G) i.val.1 i.val.2 at hi
    change f (e y) ∈ chart α (Proper.Simplex G) j.val.1 j.val.2 at hj
    have hk := vertex_index f e p he hi
    have hl := vertex_index f e p he hj
    change toVertexSize _ _ * fromVertexSize _ _ = chartArrow α i.val.1 j.val.1 i.val.2 j.val.2 (f (e y))
    rw [he y, chartArrow_vertex_cast (p y) (he y ▸ hi) (he y ▸ hj) hk hl]
    simp only [toVertexSize, fromVertexSize, dite_eq_left hk, dite_eq_left hl]
    apply Matrix.ext
    intro a c
    exact congrFun (congrFun (p y).val.2.property (Fin.cast hk a)) (Fin.cast hl c)
  from_to i y hi := by
    have hk := vertex_index f e p he hi
    let q := (p y).val.2.val
    have hq : q * q = q := (p y).val.2.property
    change fromVertexSize i.val.2 q * toVertexSize i.val.2 q = q
    simp only [toVertexSize, fromVertexSize, dite_eq_left hk]
    exact (Matrix.submatrix_mul q q id (Fin.cast hk) id (finCongr hk).bijective).symm.trans
      (congrArg (fun a => a.submatrix id id) hq)

def gluedFamily_vertexIso (b : Proper.Simplex G) :=
  ProjectionCharts.Comparison.isoGlued (projectionCharts f b) b e p (vertexComparison f e p he b)

end Bost.CrossedProduct.TransportThickNerve
