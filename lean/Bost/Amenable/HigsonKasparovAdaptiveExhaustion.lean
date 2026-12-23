module

public import Bost.Amenable.HigsonKasparovAdaptedProjection
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Metric
open scoped Topology

namespace Bost.Amenable.HigsonKasparov

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]
  [Group G] [TopologicalSpace G] (A : AffineData H G)

def adaptiveTolerance (j : ℕ) : ℝ := (1/2:ℝ)^j

theorem adaptiveTolerance_pos (j : ℕ) : 0 < adaptiveTolerance j :=
  pow_pos (by norm_num) _

theorem summable_adaptiveTolerance : Summable adaptiveTolerance :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem exists_nextProjection (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) {K : Set G} (hK : IsCompact K)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, n < m ∧ (∀ g ∈ K, ‖finiteTail H m (A.cocycle g)‖ ≤ ε) ∧
      (∀ g ∈ K, ‖affineLinearTail A n m g‖ ≤ ε) := by
  obtain ⟨m,hm₀,hm₁,hm₂⟩ := ((eventually_gt_atTop n).and
    ((eventually_affineCocycleTail_on_compact A hcocycle hK hε).and
     (eventually_affineLinearTail_on_compact A hlinear n hK hε))).exists
  exact ⟨m,hm₀,fun g hg => (hm₁ g hg).le,hm₂⟩

def nextProjection (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (K : CompactExhaustion G) (j n : ℕ) : ℕ :=
  Classical.choose (exists_nextProjection A hlinear hcocycle (K.isCompact j) n (adaptiveTolerance_pos j))

theorem nextProjection_spec (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (K : CompactExhaustion G) (j n : ℕ) :
    let m := nextProjection A hlinear hcocycle K j n
    n < m ∧ (∀ g ∈ K j, ‖finiteTail H m (A.cocycle g)‖ ≤ adaptiveTolerance j) ∧
      (∀ g ∈ K j, ‖affineLinearTail A n m g‖ ≤ adaptiveTolerance j) :=
  Classical.choose_spec (exists_nextProjection A hlinear hcocycle (K.isCompact j) n (adaptiveTolerance_pos j))

def adaptedExhaustion (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (K : CompactExhaustion G) : ℕ → ℕ
  | 0 => 0
  | j+1 => nextProjection A hlinear hcocycle K j (adaptedExhaustion hlinear hcocycle K j)

theorem adaptedExhaustion_succ (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (K : CompactExhaustion G) (j : ℕ) :
    let n := adaptedExhaustion A hlinear hcocycle K
    n j < n (j+1) ∧ (∀ g ∈ K j, ‖finiteTail H (n (j+1)) (A.cocycle g)‖ ≤ adaptiveTolerance j) ∧
      (∀ g ∈ K j, ‖affineLinearTail A (n j) (n (j+1)) g‖ ≤ adaptiveTolerance j) :=
  nextProjection_spec A hlinear hcocycle K j (adaptedExhaustion A hlinear hcocycle K j)

theorem adaptedExhaustion_strictMono (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (K : CompactExhaustion G) :
    StrictMono (adaptedExhaustion A hlinear hcocycle K) :=
  strictMono_nat_of_lt_succ fun j => (adaptedExhaustion_succ A hlinear hcocycle K j).1

theorem adaptedExhaustion_cofinal (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (K : CompactExhaustion G) :
    Tendsto (adaptedExhaustion A hlinear hcocycle K) atTop atTop :=
  (adaptedExhaustion_strictMono A hlinear hcocycle K).tendsto_atTop

theorem summable_adaptedCocycleTail (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (K : CompactExhaustion G) (g : G) :
    Summable fun j => ‖finiteTail H (adaptedExhaustion A hlinear hcocycle K (j+1)) (A.cocycle g)‖ := by
  obtain ⟨j,hj⟩ := K.exists_mem g
  rw [← summable_nat_add_iff j]
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_nat_add_iff j).mpr summable_adaptiveTolerance)
  intro k
  exact (adaptedExhaustion_succ A hlinear hcocycle K (k+j)).2.1 g (K.subset (Nat.le_add_left j k) hj)

end Bost.Amenable.HigsonKasparov
