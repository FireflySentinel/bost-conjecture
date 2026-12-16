import Bost.DL.Bar

/-! # Continuous flags from distances to failure of transporter equations -/
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

open Classical Metric
variable {V : Type*} [PseudoMetricSpace V] (D : V → Diagram G ι)

/-- Distance to the first violation of an arrow, truncated at one. -/
def margin (z : V) (a : Arrow G ι) : ℝ :=
  if  {y | a ∉ (D y).arrows}.Nonempty then
    min 1 (infDist z {y | a ∉ (D y).arrows}) else 1

omit [Fintype ι] in
theorem margin_le (z : V) (a : Arrow G ι) : margin D z a ≤ 1 := by
  unfold margin; split
  · exact min_le_left _ _
  · exact le_rfl

omit [Fintype ι] in
theorem continuous_margin (a : Arrow G ι) : Continuous fun z => margin D z a := by
  unfold margin
  split
  · exact continuous_const.min (continuous_infDist_pt _)
  · exact continuous_const

omit [Fintype ι] in
theorem le_margin {z : V} {a : Arrow G ι} {r : ℝ} (hr : r ≤ 1) :
    r ≤ margin D z a ↔ ∀ y, dist z y < r → a ∈ (D y).arrows := by
  unfold margin
  split
  next h =>
    rw [le_min_iff, and_iff_right hr,le_infDist h]
    exact ⟨fun H y hy => by by_contra h'; exact hy.not_ge (H h'),
      fun H y hy => le_of_not_gt fun h' => hy (H y h')⟩
  next h =>
    exact iff_of_true hr fun y _ => by by_contra hy; exact h ⟨y,hy⟩

omit [Fintype ι] in
theorem margin_mem {z y : V} {a : Arrow G ι} (h : dist z y < margin D z a) :
    a ∈ (D y).arrows := (le_margin D (margin_le _ _ _)).mp le_rfl _ h

omit [Fintype ι] in
theorem flag_margin (z : V) : Flag (margin D z) where
  nonneg _ := (le_margin D zero_le_one).mpr fun _ h => (dist_nonneg.not_gt h).elim
  le_one := margin_le D z
  id i := (le_margin D le_rfl).mpr fun y _ => (D y).id i
  inv i g j := (le_margin D (margin_le _ _ _)).mpr fun y h =>
    (D y).inv i g j (margin_mem D h)
  comp i g j h k := (le_margin D ((min_le_left _ _).trans (margin_le _ _ _))).mpr fun y hy =>
    (D y).comp i g j h k (margin_mem D (lt_min_iff.mp hy).1) (margin_mem D (lt_min_iff.mp hy).2)

omit [Fintype ι] in
theorem margin_pos {z : V} {a : Arrow G ι} (h : ∀ᶠ y in 𝓝 z, a ∈ (D y).arrows) :
    0 < margin D z a := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  refine lt_of_lt_of_le (lt_min zero_lt_one hr) ((le_margin D (min_le_left _ _)).mpr ?_)
  exact fun y hy => hb (show dist y z < r by rw [dist_comm]; exact (lt_min_iff.mp hy).2)

def scaled (δ : ℝ) (z : V) (a : Arrow G ι) := min 1 (margin D z a / δ)

omit [Fintype ι] in
theorem flag_scaled {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) (z : V) : Flag (scaled D δ z) where
  nonneg a := le_min zero_le_one (div_nonneg ((flag_margin D z).nonneg a) hδ.le)
  le_one _ := min_le_left _ _
  id i := by
    unfold scaled
    exact le_min le_rfl ((le_div_iff₀ hδ).mpr (by
      rw [one_mul]
      exact le_trans (by assumption) ((flag_margin D z).id i)))
  inv i g j := min_le_min le_rfl (div_le_div_of_nonneg_right ((flag_margin D z).inv i g j) hδ.le)
  comp i g j h k := by
    unfold scaled
    refine le_min ((min_le_left _ _).trans (min_le_left _ _)) ?_
    refine (min_le_min (min_le_right _ _) (min_le_right _ _)).trans ?_
    rw [min_div_div_right hδ.le]
    exact div_le_div_of_nonneg_right ((flag_margin D z).comp i g j h k) hδ.le

omit [Fintype ι] in
theorem scaled_mem {δ : ℝ} (hδ : 0 < δ) {z : V} {a : Arrow G ι}
    (h : 0 < scaled D δ z a) : a ∈ (D z).arrows := by
  apply margin_mem D (z := z)
  rw [dist_self]
  simpa only [zero_mul] using (lt_div_iff₀ hδ).mp (lt_min_iff.mp h).2

omit [Fintype ι] in
theorem continuous_scaled {δ : V → ℝ} (hδ : Continuous δ) (h : ∀ z, 0 < δ z) :
    Continuous fun z => scaled D (δ z) z :=
  continuous_pi fun _ => continuous_const.min
    ((continuous_margin _ _).div hδ fun z => (h z).ne')

end Bost.DL
