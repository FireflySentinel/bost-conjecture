module

public import Bost.LocallyCompact.CosetPath
public import Bost.LocallyCompact.HaarWords

@[expose] public section

noncomputable section
open Topology MeasureTheory

namespace Bost.LocallyCompact

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MulAction G X]

def wordPrefix {n : ℕ} (u : Fin n → HaarLabel G) (i : Fin (n+1)) : G :=
  HaarWords.groupEndpoint i.val (fun j => u ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩)

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_wordPrefix {n : ℕ} (i : Fin (n+1)) :
    Continuous fun u : Fin n → HaarLabel G => wordPrefix u i :=
  (HaarWords.continuous_groupEndpoint i.val).comp (continuous_pi fun _ => continuous_apply _)

def addedLabels {m : ℕ} (o : X) (u : Fin (m+1) → HaarLabel G) (i : Fin m) : X :=
  wordPrefix u ⟨i.val+1, by omega⟩ • o

abbrev LabelKey (X : Type*) (m l : ℕ) :=
  (Fin m → X) × (Fin (l+1) → X) × (Fin m → X)

def labelKey {m l : ℕ} (o : X) (initial : Fin (l+1) → X)
    (u : Fin (m+1) → HaarLabel G) : LabelKey X m l :=
  let h := HaarWords.groupEndpoint (m+1) u
  (addedLabels o u, (fun i => h⁻¹ • initial i), fun i => h⁻¹ • addedLabels o u i)

variable [TopologicalSpace X] [ContinuousSMul G X]

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_labelKey {m l : ℕ} (o : X) (initial : Fin (l+1) → X) :
    Continuous (labelKey (G := G) (m := m) o initial) := by
  have ha (i : Fin m) : Continuous fun u : Fin (m+1) → HaarLabel G => addedLabels o u i :=
    (continuous_wordPrefix _).smul continuous_const
  have hh : Continuous fun u : Fin (m+1) → HaarLabel G => (HaarWords.groupEndpoint (m+1) u)⁻¹ :=
    (HaarWords.continuous_groupEndpoint _).inv
  exact (continuous_pi ha).prodMk ((continuous_pi fun i => hh.smul (continuous_const (y := initial i))).prodMk
    (continuous_pi fun i => hh.smul (ha i)))

def labelBlock {m l : ℕ} (o : X) (initial : Fin (l+1) → X) (k : LabelKey X m l) :
    Set (Fin (m+1) → HaarLabel G) := labelKey o initial ⁻¹' {k}

theorem measurableSet_labelBlock [MeasurableSpace X] [BorelSpace X] [DiscreteTopology X] [Countable X]
    {m l : ℕ} (o : X) (initial : Fin (l+1) → X) (k : LabelKey X m l) :
    MeasurableSet (labelBlock (G := G) o initial k) :=
  (continuous_labelKey (G := G) o initial).measurable (measurableSet_singleton k)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem pairwiseDisjoint_labelBlock {m l : ℕ} (o : X) (initial : Fin (l+1) → X) :
    Pairwise fun k k' : LabelKey X m l => Disjoint (labelBlock (G := G) o initial k) (labelBlock o initial k') := by
  intro k k' h
  exact Set.disjoint_left.mpr fun u hi hj => h ((Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj))

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem iUnion_labelBlock {m l : ℕ} (o : X) (initial : Fin (l+1) → X) :
    (⋃ k : LabelKey X m l, labelBlock (G := G) o initial k) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  exact Set.mem_iUnion.mpr ⟨labelKey o initial u, rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem countable_labelKey_range [Countable X] {m l : ℕ} (o : X) (initial : Fin (l+1) → X) :
    (Set.range (labelKey (G := G) (m := m) o initial)).Countable := Set.to_countable _

def normalizedWindow {m l : ℕ} (key : LabelKey X m l) (old : Fin l → ℝ)
    (duration : Fin m → NNReal) : Timeline X :=
  let T := Timeline.Segments.length (List.ofFn fun j => (duration j, key.1 j))
  ⟨key.2.1 0, (List.ofFn fun i => (old i-T, key.2.1 i.succ)) ++
    Timeline.starts (-T) (List.ofFn fun j => (duration j, key.2.2 j))⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem normalize_word_eq_window {m l : ℕ} (o : X) (initial : Fin (l+1) → X)
    (u : Fin (m+1) → HaarLabel G) (old : Fin l → ℝ) (duration : Fin m → NNReal) :
    let p : Timeline X := ⟨initial 0, List.ofFn fun i => (old i, initial i.succ)⟩
    let v : Timeline.Segments X := List.ofFn fun i => (duration i, addedLabels o u i)
    Timeline.normalize (HaarWords.groupEndpoint (m+1) u) v.length (p.extendAt 0 v) =
      normalizedWindow (labelKey o initial u) old duration := by
  dsimp only
  rw [Timeline.normalize_extendAt, zero_sub]
  simp [Timeline.normalize, Timeline.shift, Timeline.act, Timeline.extendAt,
    Timeline.Segments.act, labelKey, normalizedWindow, List.map_ofFn, Function.comp_def, sub_eq_add_neg]

end Bost.LocallyCompact
