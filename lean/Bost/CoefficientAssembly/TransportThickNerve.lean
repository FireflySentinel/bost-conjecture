module

public import Bost.CoefficientAssembly.TransportNerve
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section

noncomputable section
open scoped Classical Topology BigOperators
open Finset Set CategoryTheory.Idempotents
open Bost.CoefficientAssembly

namespace Bost.CrossedProduct.TransportThickNerve

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} {X : Type*} [MulAction G X] [TopologicalSpace X]

abbrev Weights (q : ℕ) := {w : Fin (q + 1) → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

abbrev Cell {q : ℕ} (n : Fin (q + 1) → ℕ) (α : IsometricAction 𝕜 G A) (X : Type*) [MulAction G X] :=
  NerveCoordinates X n α × Weights q

abbrev Pieces (α : IsometricAction 𝕜 G A) (X : Type*) [MulAction G X] :=
  Σ q : ℕ, Σ n : Fin (q + 1) → ℕ, Cell n α X

def pushWeights {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) (w : Weights r) :
    Weights s :=
  ⟨fun j => ∑ i : Fin (r+1), if f i = j then w.val i else 0, by
    refine ⟨fun j => sum_nonneg fun i _ => ?_, ?_⟩
    · split
      · exact w.property.1 i
      · exact le_rfl
    · rw [sum_comm]
      simpa using w.property.2⟩

theorem continuous_pushWeights {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) :
    Continuous (pushWeights f) := by
  have h (j : Fin (s+1)) : Continuous fun w : Weights r =>
      ∑ i : Fin (r+1), if f i = j then w.val i else 0 := by
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases he : f i = j
    · simp only [he, ite_true]
      exact (continuous_apply i).comp continuous_subtype_val
    · simp only [he, ite_false]
      exact continuous_const
  exact continuous_induced_rng.mpr (continuous_pi h)

inductive Rel (α : IsometricAction 𝕜 G A) (X : Type*) [MulAction G X] : Pieces α X → Pieces α X → Prop
  | face {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) {n : Fin (s+1) → ℕ}
      (p : NerveCoordinates X n α) (w : Weights r) :
      Rel α X ⟨r, n ∘ f, p.precomp f, w⟩ ⟨s, n, p, pushWeights f w⟩

abbrev Realization (α : IsometricAction 𝕜 G A) (X : Type*) [MulAction G X] := Quot (Rel α X)

def realize (p : Pieces α X) : Realization α X := Quot.mk _ p

theorem face_realize {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) {n : Fin (s+1) → ℕ}
    (p : NerveCoordinates X n α) (w : Weights r) :
    realize ⟨r, n ∘ f, p.precomp f, w⟩ = realize ⟨s, n, p, pushWeights f w⟩ :=
  Quot.sound (Rel.face f p w)

def leftCut {q : ℕ} (w : Weights q) (i : Fin (q + 1)) : ℝ :=
  ∑ j with j < i, w.val j

def rightCut {q : ℕ} (w : Weights q) (i : Fin (q + 1)) : ℝ :=
  ∑ j with j ≤ i, w.val j

private theorem rightCut_le_leftCut {q : ℕ} (w : Weights q) {i j : Fin (q + 1)}
    (h : i < j) : rightCut w i ≤ leftCut w j := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => w.property.1 k)
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (mem_filter.mp hk).2 h⟩

private theorem rightCut_eq_leftCut_add {q : ℕ} (w : Weights q) (i : Fin (q + 1)) :
    rightCut w i = leftCut w i + w.val i := by
  have he : univ.filter (· ≤ i) = insert i (univ.filter (· < i)) := by
    ext j
    simp [le_iff_lt_or_eq, or_comm, eq_comm]
  rw [rightCut, he, sum_insert (by simp), add_comm, leftCut]

private theorem cut_eq {q : ℕ} (w : Weights q) {s : ℝ} {i j : Fin (q + 1)}
    (hi : leftCut w i < s ∧ s < rightCut w i) (hj : leftCut w j < s ∧ s < rightCut w j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · linarith [rightCut_le_leftCut w h]
  · exact h
  · linarith [rightCut_le_leftCut w h]

private theorem pushWeights_apply_in {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1))
    (w : Weights r) (i : Fin (r+1)) : (pushWeights f w).val (f i) = w.val i := by
  simp [pushWeights, f.injective.eq_iff]

private theorem pushWeights_apply_out {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1))
    (w : Weights r) {j : Fin (s+1)} (h : j ∉ Set.range f) :
    (pushWeights f w).val j = 0 := by
  change ∑ i : Fin (r+1), (if f i = j then w.val i else 0) = 0
  exact sum_eq_zero fun i _ => ite_eq_right (fun hij => h ⟨i, hij⟩)

private theorem leftCut_push {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1))
    (w : Weights r) (i : Fin (r+1)) :
    leftCut (pushWeights f w) (f i) = leftCut w i := by
  classical
  change ∑ j ∈ univ.filter (· < f i), (∑ k : Fin (r+1), if f k = j then w.val k else 0) = _
  rw [sum_comm]
  simp [leftCut, sum_filter, f.lt_iff_lt]

private theorem rightCut_push {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1))
    (w : Weights r) (i : Fin (r+1)) :
    rightCut (pushWeights f w) (f i) = rightCut w i := by
  rw [rightCut_eq_leftCut_add, rightCut_eq_leftCut_add, leftCut_push, pushWeights_apply_in]

def Hits (p : Pieces α X) (t : ℝ) (i : Fin (p.1 + 1)) : Prop :=
  leftCut p.2.2.2 i < t ∧ t < rightCut p.2.2.2 i

theorem hits_unique (p : Pieces α X) (t : ℝ) {i j : Fin (p.1 + 1)}
    (hi : Hits p t i) (hj : Hits p t j) : i = j :=
  cut_eq _ hi hj

def pickPiece (t : ℝ) (p : Pieces α X) : Option (Σ n : ℕ, CrossedPositioned α X (Fin n)) :=
  if h : ∃ i, Hits p t i then
    some (transportIdempotentEquiv (p.2.2.1.vertex h.choose))
  else none

theorem pickPiece_of_hit (p : Pieces α X) {t : ℝ} {i : Fin (p.1 + 1)} (h : Hits p t i) :
    pickPiece t p = some (transportIdempotentEquiv (p.2.2.1.vertex i)) := by
  let he : ∃ j, Hits p t j := ⟨i, h⟩
  rw [pickPiece, dite_eq_left he, hits_unique p t he.choose_spec h]

theorem hits_push {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) {n : Fin (s+1) → ℕ}
    (p : NerveCoordinates X n α) (w : Weights r) (t : ℝ) (i : Fin (r+1)) :
    Hits ⟨s, n, p, pushWeights f w⟩ t (f i) ↔ Hits ⟨r, n ∘ f, p.precomp f, w⟩ t i := by
  simp only [Hits, leftCut_push, rightCut_push]

private theorem hits_in_range {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) {n : Fin (s+1) → ℕ}
    (p : NerveCoordinates X n α) (w : Weights r) {t : ℝ} {i : Fin (s+1)}
    (h : Hits ⟨s, n, p, pushWeights f w⟩ t i) : i ∈ Set.range f := by
  by_contra hn
  have he := pushWeights_apply_out f w hn
  have hr : rightCut (pushWeights f w) i = leftCut (pushWeights f w) i := by
    rw [rightCut_eq_leftCut_add, he, add_zero]
  exact not_lt_of_ge h.1.le (hr ▸ h.2)

theorem pickPiece_rel (t : ℝ) {p q : Pieces α X} (h : Rel α X p q) :
    pickPiece t p = pickPiece t q := by
  cases h with
  | face f p w =>
    by_cases h : ∃ i, Hits ⟨_, _, p.precomp f, w⟩ t i
    · obtain ⟨i, hi⟩ := h
      have hj := (hits_push f p w t i).mpr hi
      rw [pickPiece_of_hit _ hi, pickPiece_of_hit _ hj]
      rfl
    · have hn : ¬ ∃ i, Hits ⟨_, _, p, pushWeights f w⟩ t i := by
        rintro ⟨i, hi⟩
        obtain ⟨j, rfl⟩ := hits_in_range f p w hi
        exact h ⟨j, (hits_push f p w t j).mp hi⟩
      rw [pickPiece, dite_eq_right h, pickPiece, dite_eq_right hn]

def pickVertex (t : ℝ) (p : Realization α X) : Option (Σ n : ℕ, CrossedPositioned α X (Fin n)) :=
  Quot.liftOn p (pickPiece t) (fun _ _ => pickPiece_rel t)

@[simp] theorem pickVertex_realize (t : ℝ) (p : Pieces α X) :
    pickVertex t (realize p) = pickPiece t p := rfl

variable (α X) in
def chart (t : ℝ) (m : ℕ) : Set (Realization α X) :=
  {p | ∃ v : CrossedPositioned α X (Fin m), pickVertex t p = some ⟨m, v⟩}

theorem mem_chart_realize (p : Pieces α X) (t : ℝ) (m : ℕ) :
    realize p ∈ chart α X t m ↔ ∃ i, p.2.1 i = m ∧ Hits p t i := by
  constructor
  · rintro ⟨v, hv⟩
    change pickPiece t p = some ⟨m, v⟩ at hv
    by_cases h : ∃ i, Hits p t i
    · refine ⟨h.choose, ?_, h.choose_spec⟩
      rw [pickPiece_of_hit p h.choose_spec] at hv
      exact congrArg Sigma.fst (Option.some.inj hv)
    · simp [pickPiece, h] at hv
  · rintro ⟨i, hi, h⟩
    change p.2.1 i = m at hi
    let z := transportIdempotentEquiv (p.2.2.1.vertex i)
    have he : z.1 = m := hi
    refine ⟨he ▸ z.2, ?_⟩
    change pickPiece t p = some ⟨m, he ▸ z.2⟩
    rw [pickPiece_of_hit _ h]
    exact congrArg some (Sigma.ext he (by cases he; rfl))

theorem isOpen_cell_hits {q : ℕ} {n : Fin (q + 1) → ℕ}
    (t : ℝ) (i : Fin (q + 1)) : IsOpen {p : Cell n α X | Hits ⟨q, n, p⟩ t i} := by
  change IsOpen ({p : Cell n α X | leftCut p.2 i < t} ∩ {p | t < rightCut p.2 i})
  refine (isOpen_lt ?_ continuous_const).inter (isOpen_lt continuous_const ?_)
  · exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd.subtype_val
  · exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd.subtype_val

theorem isOpen_chart (t : ℝ) (m : ℕ) : IsOpen (chart α X t m) := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  refine isOpen_sigma_iff.mpr fun q => isOpen_sigma_iff.mpr fun n => ?_
  have he : (Sigma.mk q ∘ Sigma.mk n) ⁻¹' (realize ⁻¹' chart α X t m) =
      ⋃ i : { i : Fin (q+1) // n i = m }, {p : Cell n α X | Hits ⟨q, n, p⟩ t i} := by
    ext p
    simpa only [Set.mem_preimage, Function.comp_apply, mem_iUnion, mem_ofPred_eq, Subtype.exists,
      exists_prop] using mem_chart_realize (⟨q, n, p⟩ : Pieces α X) t m
  change IsOpen ((Sigma.mk q ∘ Sigma.mk n) ⁻¹' (realize ⁻¹' chart α X t m))
  rw [he]
  exact isOpen_iUnion fun i => isOpen_cell_hits _ _

theorem cover_charts : (⋃ (i : ℝ × ℕ), chart α X i.1 i.2) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  refine Quot.inductionOn p fun u => ?_
  let w := u.2.2.2
  obtain ⟨i, hi⟩ : ∃ i, 0 < w.val i := by
    by_contra! h
    have he (i) : w.val i = 0 := le_antisymm (h i) (w.property.1 i)
    have hs := w.property.2
    simp [he] at hs
  let t := (leftCut w i + rightCut w i) / 2
  have ht : Hits u t i := by
    have hr := rightCut_eq_leftCut_add w i
    change leftCut w i < t ∧ t < rightCut w i
    dsimp [t]
    constructor <;> linarith
  exact mem_iUnion.mpr ⟨(t, u.2.1 i), (mem_chart_realize u t _).mpr ⟨i, rfl, ht⟩⟩

def chartVertex (t : ℝ) (m : ℕ) (d : CrossedPositioned α X (Fin m)) (p : Realization α X) :
    CrossedPositioned α X (Fin m) :=
  if h : p ∈ chart α X t m then h.choose else d

theorem chartVertex_eq (t : ℝ) (m : ℕ) (d : CrossedPositioned α X (Fin m))
    (p : Realization α X) (v : CrossedPositioned α X (Fin m))
    (h : pickVertex t p = some ⟨m, v⟩) : chartVertex t m d p = v := by
  let hc : p ∈ chart α X t m := ⟨v,h⟩
  rw [chartVertex, dite_eq_left hc]
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj (hc.choose_spec.symm.trans h))).2

def vertexAt {q : ℕ} {n : Fin (q + 1) → ℕ} (p : NerveCoordinates X n α) (i : Fin (q + 1)) :
    CrossedPositioned α X (Fin (n i)) := (transportIdempotentEquiv (p.vertex i)).2

theorem chartVertex_of_hit_cast (p : Pieces α X) {t : ℝ} {i : Fin (p.1 + 1)} (h : Hits p t i)
    {m : ℕ} (hi : p.2.1 i = m) (d : CrossedPositioned α X (Fin m)) (a : Fin m) :
    (chartVertex t m d (realize p)).val.1 a = p.2.2.1.val.1 ⟨i, Fin.cast hi.symm a⟩ := by
  subst m
  rw [chartVertex_eq t (p.2.1 i) d (realize p) (vertexAt p.2.2.1 i) (pickPiece_of_hit p h)]
  rfl

theorem continuous_piece_vertex {q : ℕ} {n : Fin (q + 1) → ℕ} (i : Fin (q+1)) :
    Continuous fun p : Cell n α X => vertexAt p.1 i := by
  apply continuous_induced_rng.mpr
  have hx : Continuous fun (p : Cell n α X) (a : Fin (n i)) => p.1.val.1 ⟨i,a⟩ :=
    continuous_pi fun a => (continuous_apply (⟨i,a⟩ : Σ j, Fin (n j))).comp continuous_fst.subtype_val.fst
  have hy : Continuous fun p : Cell n α X => p.1.val.2.val i i :=
    (continuous_apply i).comp ((continuous_apply i).comp continuous_fst.subtype_val.snd.subtype_val)
  exact hx.prodMk (hy.subtype_mk (p := fun a : Matrix (Fin (n i)) (Fin (n i)) (CrossedProduct α) =>
    a * a = a) (fun p => p.1.val.2.property i i i))

private theorem continuousAt_pieces {Y : Type*} [TopologicalSpace Y] {g : Pieces α X → Y}
    {q : ℕ} {n : Fin (q+1) → ℕ} {p : Cell n α X}
    (h : ContinuousAt (fun v : Cell n α X => g ⟨q,n,v⟩) p) : ContinuousAt g ⟨q,n,p⟩ := by
  rw [ContinuousAt, Sigma.nhds_mk, Filter.tendsto_map'_iff,
    Sigma.nhds_mk, Filter.tendsto_map'_iff]
  exact h

theorem continuousOn_chartVertex (t : ℝ) (m : ℕ) (d : CrossedPositioned α X (Fin m)) :
    ContinuousOn (chartVertex t m d) (chart α X t m) := by
  apply (isQuotientMap_quot_mk.continuousOn_isOpen_iff (isOpen_chart (α := α) (X := X) t m)).mpr
  rintro ⟨q,n,p⟩ hp
  obtain ⟨i, hi, hit⟩ := (mem_chart_realize (⟨q,n,p⟩ : Pieces α X) t m).mp hp
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pieces
  let v : Cell n α X → CrossedPositioned α X (Fin (n i)) :=
    fun u => vertexAt u.1 i
  have hc : Continuous v := continuous_piece_vertex i
  change n i = m at hi
  subst m
  refine hc.continuousAt.congr ?_
  filter_upwards [(isOpen_cell_hits (α := α) (X := X) (n := n) t i).mem_nhds hit] with u hu
  exact (chartVertex_eq t (n i) d (realize ⟨q,n,u⟩) (v u) (pickPiece_of_hit _ hu)).symm

def vertexPiece {m : ℕ} (v : CrossedPositioned α X (Fin m)) : Pieces α X :=
  ⟨0, (fun _ => m),
    (⟨(fun i => v.val.1 i.2, ⟨fun _ _ => v.val.2.val, fun _ _ _ => v.val.2.property⟩),
      (fun i g j h => (mem_crossedEndomorphisms _ _).1 v.property i.2 j.2 g h)⟩,
      ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩)⟩

def vertex {m : ℕ} (v : CrossedPositioned α X (Fin m)) : Realization α X := realize (vertexPiece v)

theorem continuous_vertex (m : ℕ) :
    Continuous (vertex (α := α) (X := X) (m := m)) := by
  refine continuous_quot_mk.comp ((continuous_sigmaMk (i := 0)).comp
    ((continuous_sigmaMk (i := fun _ => m)).comp ?_))
  refine Continuous.prodMk ?_ continuous_const
  apply Continuous.subtype_mk
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun i => (continuous_apply i.2).comp continuous_subtype_val.fst
  · exact (continuous_pi fun _ => continuous_pi fun _ =>
      continuous_subtype_val.snd.subtype_val).subtype_mk _

private theorem hits_vertexPiece {m : ℕ} (v : CrossedPositioned α X (Fin m)) (t : ℝ) (i : Fin 1) :
    Hits (vertexPiece v) t i ↔ 0 < t ∧ t < 1 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have hl : univ.filter (fun j : Fin 1 => j < 0) = ∅ := by
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    simp [hj]
  have hr : univ.filter (fun j : Fin 1 => j ≤ 0) = Finset.univ := by
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    simp [hj]
  change (∑ j ∈ univ.filter (fun j : Fin 1 => j < 0), (1 : ℝ)) < t ∧
    t < (∑ j ∈ univ.filter (fun j : Fin 1 => j ≤ 0), (1 : ℝ)) ↔ 0 < t ∧ t < 1
  rw [hl, hr]
  simp

theorem mem_chart_vertex {m k : ℕ} (v : CrossedPositioned α X (Fin m)) (t : ℝ) :
    vertex v ∈ chart α X t k ↔ m = k ∧ 0 < t ∧ t < 1 := by
  change realize (vertexPiece v) ∈ chart α X t k ↔ _
  rw [mem_chart_realize]
  constructor
  · rintro ⟨i, he, hi⟩
    exact ⟨he, (hits_vertexPiece v t i).mp hi⟩
  · rintro ⟨he, ht⟩
    exact ⟨0, he, (hits_vertexPiece v t 0).mpr ht⟩

theorem chartVertex_vertex {m : ℕ} (v d : CrossedPositioned α X (Fin m)) {t : ℝ}
    (h : vertex v ∈ chart α X t m) : chartVertex t m d (vertex v) = v := by
  refine chartVertex_eq t m d (vertex v) v ?_
  exact pickPiece_of_hit (vertexPiece v)
    ((hits_vertexPiece v t 0).mpr ((mem_chart_vertex v t).mp h).2)

theorem chartVertex_vertex_cast {m k : ℕ} (v : CrossedPositioned α X (Fin m))
    (d : CrossedPositioned α X (Fin k)) {t : ℝ} (h : vertex v ∈ chart α X t k)
    (hk : k = m) (a : Fin k) : (chartVertex t k d (vertex v)).val.1 a = v.val.1 (Fin.cast hk a) := by
  subst k
  rw [chartVertex_vertex v d h]
  rfl

abbrev ArrowValue (α : IsometricAction 𝕜 G A) :=
  Σ n : ℕ × ℕ, Matrix (Fin n.1) (Fin n.2) (CrossedProduct α)

def pieceArrow (t s : ℝ) (p : Pieces α X) : Option (ArrowValue α) :=
  if hi : ∃ i, Hits p t i then
    if hj : ∃ j, Hits p s j then
      some ⟨(p.2.1 hi.choose, p.2.1 hj.choose), p.2.2.1.val.2.val hi.choose hj.choose⟩
    else none
  else none

private theorem pieceArrow_of_hit (p : Pieces α X) {t s : ℝ} {i j : Fin (p.1 + 1)}
    (hi : Hits p t i) (hj : Hits p s j) :
    pieceArrow t s p = some ⟨(p.2.1 i, p.2.1 j), p.2.2.1.val.2.val i j⟩ := by
  let he : ∃ k, Hits p t k := ⟨i, hi⟩
  let hf : ∃ k, Hits p s k := ⟨j, hj⟩
  rw [pieceArrow, dite_eq_left he, dite_eq_left hf,
    hits_unique p t he.choose_spec hi, hits_unique p s hf.choose_spec hj]

private theorem hit_exists_push {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) {n : Fin (s+1) → ℕ}
    (p : NerveCoordinates X n α) (w : Weights r) (t : ℝ) :
    (∃ i, Hits ⟨r, n ∘ f, p.precomp f, w⟩ t i) ↔ (∃ j, Hits ⟨s, n, p, pushWeights f w⟩ t j) := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨f i, (hits_push f p w t i).mpr hi⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := hits_in_range f p w hj
    exact ⟨i, (hits_push f p w t i).mp hj⟩

theorem pieceArrow_rel (t s : ℝ) {p q : Pieces α X} (h : Rel α X p q) :
    pieceArrow t s p = pieceArrow t s q := by
  cases h with
  | face f p w =>
    by_cases ht : ∃ i, Hits ⟨_, _, p.precomp f, w⟩ t i
    · by_cases hs : ∃ j, Hits ⟨_, _, p.precomp f, w⟩ s j
      · obtain ⟨i, hi⟩ := ht
        obtain ⟨j, hj⟩ := hs
        rw [pieceArrow_of_hit _ hi hj, pieceArrow_of_hit _
          ((hits_push f p w t i).mpr hi) ((hits_push f p w s j).mpr hj)]
        rfl
      · rw [pieceArrow, dite_eq_left ht, dite_eq_right hs, pieceArrow,
          dite_eq_left ((hit_exists_push f p w t).mp ht),
          dite_eq_right ((hit_exists_push f p w s).not.mp hs)]
    · rw [pieceArrow, dite_eq_right ht, pieceArrow, dite_eq_right ((hit_exists_push f p w t).not.mp ht)]

def pickArrow (t s : ℝ) (p : Realization α X) : Option (ArrowValue α) :=
  Quot.liftOn p (pieceArrow t s) (fun _ _ => pieceArrow_rel t s)

variable (α) in
def chartArrow (t s : ℝ) (m n : ℕ) (p : Realization α X) :
    Matrix (Fin m) (Fin n) (CrossedProduct α) :=
  match pickArrow t s p with
  | none => 0
  | some ⟨(a,b), u⟩ => if h : m = a ∧ n = b then u.submatrix (Fin.cast h.1) (Fin.cast h.2) else 0

theorem chartArrow_of_hit (p : Pieces α X) {t s : ℝ} {i j : Fin (p.1+1)}
    (hi : Hits p t i) (hj : Hits p s j) :
    chartArrow α t s (p.2.1 i) (p.2.1 j) (realize p) = p.2.2.1.val.2.val i j := by
  unfold chartArrow
  change (match pieceArrow t s p with
    | none => 0
    | some ⟨(a,b), u⟩ => if h : p.2.1 i = a ∧ p.2.1 j = b
      then u.submatrix (Fin.cast h.1) (Fin.cast h.2) else 0) = _
  rw [pieceArrow_of_hit _ hi hj]
  exact dite_eq_left ⟨rfl,rfl⟩

theorem chartArrow_of_hit_cast (p : Pieces α X) {t s : ℝ} {i j : Fin (p.1+1)}
    (hi : Hits p t i) (hj : Hits p s j) {a b : ℕ} (ha : p.2.1 i = a) (hb : p.2.1 j = b) :
    chartArrow α t s a b (realize p) =
      (p.2.2.1.val.2.val i j).submatrix (Fin.cast ha.symm) (Fin.cast hb.symm) := by
  subst a
  subst b
  exact chartArrow_of_hit p hi hj

theorem chartArrow_vertex {m : ℕ} (v : CrossedPositioned α X (Fin m)) {t s : ℝ}
    (ht : vertex v ∈ chart α X t m) (hs : vertex v ∈ chart α X s m) :
    chartArrow α t s m m (vertex v) = v.val.2.val :=
  chartArrow_of_hit (vertexPiece v) ((hits_vertexPiece v t 0).mpr ((mem_chart_vertex v t).mp ht).2)
    ((hits_vertexPiece v s 0).mpr ((mem_chart_vertex v s).mp hs).2)

theorem chartArrow_vertex_cast {m a b : ℕ} (v : CrossedPositioned α X (Fin m))
    {t s : ℝ} (ht : vertex v ∈ chart α X t a) (hs : vertex v ∈ chart α X s b)
    (ha : a = m) (hb : b = m) :
    chartArrow α t s a b (vertex v) = v.val.2.val.submatrix (Fin.cast ha) (Fin.cast hb) := by
  subst a
  subst b
  exact chartArrow_vertex v ht hs

theorem continuousOn_chartArrow (t s : ℝ) (a b : ℕ) :
    ContinuousOn (chartArrow α (X := X) t s a b) (chart α X t a ∩ chart α X s b) := by
  apply (isQuotientMap_quot_mk.continuousOn_isOpen_iff
    ((isOpen_chart (α := α) (X := X) t a).inter (isOpen_chart s b))).mpr
  rintro ⟨q,n,p⟩ hp
  obtain ⟨i, hi, hit⟩ := (mem_chart_realize (⟨q,n,p⟩ : Pieces α X) t a).mp hp.1
  obtain ⟨j, hj, hjt⟩ := (mem_chart_realize (⟨q,n,p⟩ : Pieces α X) s b).mp hp.2
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pieces
  have hv : Continuous fun v : Cell n α X => v.1.val.2.val i j :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst.subtype_val.snd.subtype_val)
  change n i = a at hi
  change n j = b at hj
  subst a
  subst b
  refine hv.continuousAt.congr ?_
  filter_upwards [(isOpen_cell_hits (α := α) (X := X) (n := n) t i).mem_nhds hit,
    (isOpen_cell_hits (α := α) (X := X) (n := n) s j).mem_nhds hjt] with u hu hw
  exact (chartArrow_of_hit ⟨q,n,u⟩ hu hw).symm

theorem chartArrow_comp {t s r : ℝ} {a b c : ℕ} {p : Realization α X}
    (hp : p ∈ chart α X t a) (hq : p ∈ chart α X s b) (hr : p ∈ chart α X r c) :
    chartArrow α t s a b p * chartArrow α s r b c p = chartArrow α t r a c p := by
  induction p using Quot.inductionOn with
  | _ p =>
    obtain ⟨i, rfl, hi⟩ := (mem_chart_realize p t a).mp hp
    obtain ⟨j, rfl, hj⟩ := (mem_chart_realize p s b).mp hq
    obtain ⟨k, rfl, hk⟩ := (mem_chart_realize p r c).mp hr
    change chartArrow α t s _ _ (realize p) * chartArrow α s r _ _ (realize p) =
      chartArrow α t r _ _ (realize p)
    rw [chartArrow_of_hit p hi hj, chartArrow_of_hit p hj hk, chartArrow_of_hit p hi hk]
    exact p.2.2.1.val.2.property i j k

theorem chartArrow_matches {t s : ℝ} {a b : ℕ} {p : Realization α X}
    (hp : p ∈ chart α X t a) (hq : p ∈ chart α X s b)
    (d : CrossedPositioned α X (Fin a)) (e : CrossedPositioned α X (Fin b)) :
    MatchesPositions (chartVertex t a d p).val.1 (chartVertex s b e p).val.1 (chartArrow α t s a b p) := by
  induction p using Quot.inductionOn with
  | _ p =>
    obtain ⟨i, rfl, hi⟩ := (mem_chart_realize p t a).mp hp
    obtain ⟨j, rfl, hj⟩ := (mem_chart_realize p s b).mp hq
    change MatchesPositions (chartVertex t _ d (realize p)).val.1 (chartVertex s _ e (realize p)).val.1
      (chartArrow α t s _ _ (realize p))
    rw [chartArrow_of_hit p hi hj,
      chartVertex_eq t (p.2.1 i) d (realize p) (vertexAt p.2.2.1 i) (pickPiece_of_hit p hi),
      chartVertex_eq s (p.2.1 j) e (realize p) (vertexAt p.2.2.1 j) (pickPiece_of_hit p hj)]
    exact fun a b g h => p.2.2.1.property ⟨i,a⟩ g ⟨j,b⟩ h

end Bost.CrossedProduct.TransportThickNerve
