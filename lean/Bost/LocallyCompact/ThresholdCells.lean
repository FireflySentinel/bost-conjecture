module

public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

noncomputable section
open Set Topology

namespace Bost.LocallyCompact

inductive IntervalCell where
  | left
  | below
  | threshold
  | above
  | right
  deriving DecidableEq

namespace IntervalCell

variable {l t u : ℝ}

def region (l t u : ℝ) : IntervalCell → Set ℝ
  | left => {l}
  | below => Ioo l t
  | threshold => {t}
  | above => Ioo t u
  | right => {u}

def closedRegion (l t u : ℝ) : IntervalCell → Set ℝ
  | left => {l}
  | below => Icc l t
  | threshold => {t}
  | above => Icc t u
  | right => {u}

theorem closure_region (hl : l < t) (hu : t < u) (c : IntervalCell) :
    closure (region l t u c) = closedRegion l t u c := by
  cases c
  · exact isClosed_singleton.closure_eq
  · exact closure_Ioo hl.ne
  · exact isClosed_singleton.closure_eq
  · exact closure_Ioo hu.ne
  · exact isClosed_singleton.closure_eq

theorem isCompact_closedRegion (c : IntervalCell) : IsCompact (closedRegion l t u c) := by
  cases c
  · exact isCompact_singleton
  · exact isCompact_Icc
  · exact isCompact_singleton
  · exact isCompact_Icc
  · exact isCompact_singleton

def ofPoint (l t u x : ℝ) : IntervalCell :=
  if x = l then left else if x < t then below else if x = t then threshold else
    if x = u then right else above

theorem mem_region_ofPoint {x : ℝ} (h : x ∈ Icc l u) :
    x ∈ region l t u (ofPoint l t u x) := by
  unfold ofPoint
  split_ifs with h₁ h₂ h₃ h₄
  · exact h₁
  · exact ⟨lt_of_le_of_ne h.1 (Ne.symm h₁),h₂⟩
  · exact h₃
  · exact h₄
  · exact ⟨lt_of_le_of_ne (le_of_not_gt h₂) (Ne.symm h₃),lt_of_le_of_ne h.2 h₄⟩

def active : IntervalCell → Prop
  | threshold | above | right => True
  | _ => False

theorem active_iff {x : ℝ} (hl : l < t) (hu : t < u) {c : IntervalCell}
    (hx : x ∈ region l t u c) : c.active ↔ t ≤ x := by
  cases c
  · have he : x = l := hx
    simpa [active,he] using hl
  · simp only [active, false_iff]
    exact not_le_of_gt hx.2
  · have he : x = t := hx
    simp [active,he]
  · simpa only [active,true_iff] using hx.1.le
  · have he : x = u := hx
    simpa [active,he] using hu.le

theorem le_of_active_of_mem_closed (hu : t < u) {c : IntervalCell}
    (hc : c.active) {x : ℝ} (hx : x ∈ closedRegion l t u c) : t ≤ x := by
  cases c
  · exact False.elim hc
  · exact False.elim hc
  · have he : x = t := hx
    exact he ▸ le_rfl
  · exact hx.1
  · have he : x = u := hx
    exact he ▸ hu.le

variable {ι : Type*} (l t u : ι → ℝ)

def rectangle (shape : ι → IntervalCell) : Set (ι → ℝ) :=
  univ.pi (fun i => region (l i) (t i) (u i) (shape i))

def closedRectangle (shape : ι → IntervalCell) : Set (ι → ℝ) :=
  univ.pi (fun i => closedRegion (l i) (t i) (u i) (shape i))

theorem closure_rectangle (hl : ∀ i, l i < t i) (hu : ∀ i, t i < u i)
    (shape : ι → IntervalCell) : closure (rectangle l t u shape) = closedRectangle l t u shape := by
  rw [rectangle,closure_pi_set,closedRectangle]
  exact pi_congr rfl (fun i _ => closure_region (hl i) (hu i) (shape i))

theorem isCompact_closedRectangle (shape : ι → IntervalCell) :
    IsCompact (closedRectangle l t u shape) :=
  isCompact_univ_pi fun i => isCompact_closedRegion (shape i)

theorem active_mono_of_face (hl : ∀ i, l i < t i) (hu : ∀ i, t i < u i)
    {shape face : ι → IntervalCell} {x : ι → ℝ} (hf : x ∈ rectangle l t u face)
    (hc : x ∈ closure (rectangle l t u shape)) :
    {i | (shape i).active} ⊆ {i | (face i).active} := by
  rw [closure_rectangle l t u hl hu] at hc
  intro i hi
  exact (active_iff (hl i) (hu i) (hf i (mem_univ i))).mpr
    (le_of_active_of_mem_closed (hu i) hi (hc i (mem_univ i)))

end IntervalCell
end Bost.LocallyCompact
