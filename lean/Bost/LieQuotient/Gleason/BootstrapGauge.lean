module

public import Bost.LieQuotient.Gleason.Conv

@[expose] public section

open Set Filter Topology MeasureTheory Pointwise

namespace Bost.LieQuotient.Gleason.Bootstrap

variable {G : Type*} [Group G]

noncomputable def listGauge (w : G → ℝ) (U : Set G) (x : G) : ℝ :=
  sInf ((fun l : List G => (l.map w).sum) '' {l : List G | l.prod⁻¹ * x ∈ U})

noncomputable def listBump (w : G → ℝ) (U : Set G) (x : G) : ℝ :=
  max 0 (1 - listGauge w U x)

variable {w : G → ℝ} {U : Set G}

theorem listGauge_nonneg (hw : ∀ g, 0 ≤ w g) (x : G) : 0 ≤ listGauge w U x := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨l, -, rfl⟩
  refine List.sum_nonneg fun a ha => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  exact hw b

theorem listGauge_le (hw : ∀ g, 0 ≤ w g) {x : G} {l : List G} (hl : l.prod⁻¹ * x ∈ U) :
    listGauge w U x ≤ (l.map w).sum := by
  refine csInf_le ⟨0, ?_⟩ ⟨l, hl, rfl⟩
  rintro _ ⟨l', -, rfl⟩
  refine List.sum_nonneg fun a ha => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  exact hw b

theorem exists_lt_of_listGauge_lt (h1 : (1 : G) ∈ U) {x : G} {t : ℝ} (ht : listGauge w U x < t) :
    ∃ l : List G, l.prod⁻¹ * x ∈ U ∧ (l.map w).sum < t := by
  have hne : ((fun l : List G => (l.map w).sum) '' {l : List G | l.prod⁻¹ * x ∈ U}).Nonempty :=
    ⟨_, [x], by simpa using h1, rfl⟩
  obtain ⟨_, ⟨l, hl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne ht
  exact ⟨l, hl, hlt⟩

theorem listGauge_mul_le (hw : ∀ g, 0 ≤ w g) (h1 : (1 : G) ∈ U) (h y : G) :
    listGauge w U (h * y) ≤ w h + listGauge w U y := by
  rw [← sub_le_iff_le_add']
  refine le_csInf ⟨_, [y], by simpa using h1, rfl⟩ ?_
  rintro _ ⟨l, hl, rfl⟩
  rw [sub_le_iff_le_add']
  have := listGauge_le (U := U) hw (x := h * y) (l := h :: l) (by simpa [mul_assoc] using hl)
  simpa using this

theorem listBump_nonneg (x : G) : 0 ≤ listBump w U x := by
  unfold listBump
  exact le_max_left _ _

theorem listBump_le_one (hw : ∀ g, 0 ≤ w g) (x : G) : listBump w U x ≤ 1 := by
  unfold listBump
  exact max_le zero_le_one (sub_le_self 1 (listGauge_nonneg hw x))

theorem listBump_eq_one (hw : ∀ g, 0 ≤ w g) {x : G} (hx : x ∈ U) : listBump w U x = 1 := by
  have h0 : listGauge w U x = 0 :=
    le_antisymm (by simpa using listGauge_le (U := U) hw (x := x) (l := []) (by simpa using hx))
      (listGauge_nonneg hw x)
  unfold listBump
  rw [h0]
  norm_num

theorem abs_dlt_listBump_le (hw : ∀ g, 0 ≤ w g) (h1 : (1 : G) ∈ U) {g : G} {c : ℝ}
    (hg : w g ≤ c) (hg' : w g⁻¹ ≤ c) (x : G) : |dlt g (listBump w U) x| ≤ c := by
  have ha : listGauge w U x ≤ w g + listGauge w U (g⁻¹ * x) := by
    simpa using listGauge_mul_le hw h1 g (g⁻¹ * x)
  have hb := listGauge_mul_le hw h1 g⁻¹ x
  have hc : 0 ≤ c := (hw g).trans hg
  have hA := listBump_nonneg (w := w) (U := U) x
  have hB := listBump_nonneg (w := w) (U := U) (g⁻¹ * x)
  simp only [dlt]
  rw [abs_le]
  constructor
  · have : listBump w U (g⁻¹ * x) ≤ listBump w U x + c := by
      refine max_le (by linarith) ?_
      have : 1 - listGauge w U x ≤ listBump w U x := le_max_right _ _
      linarith
    linarith
  · have : listBump w U x ≤ listBump w U (g⁻¹ * x) + c := by
      refine max_le (by linarith) ?_
      have : 1 - listGauge w U (g⁻¹ * x) ≤ listBump w U (g⁻¹ * x) := le_max_right _ _
      linarith
    linarith

theorem exists_of_listBump_ne_zero (h1 : (1 : G) ∈ U) {x : G} (hx : listBump w U x ≠ 0) :
    ∃ l : List G, l.prod⁻¹ * x ∈ U ∧ (l.map w).sum < 1 := by
  refine exists_lt_of_listGauge_lt h1 ?_
  by_contra h
  exact hx (max_eq_left (by linarith [not_lt.1 h]))

theorem isBump_listBump [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] (hw : ∀ g, 0 ≤ w g) (h1 : (1 : G) ∈ U) (hU : IsOpen U) {K : Set G}
    (hK : IsCompact K) (hsupp : ∀ x, listBump w U x ≠ 0 → x ∈ K) : IsBump (listBump w U) := by
  have hlsc : LowerSemicontinuous (listBump w U) := by
    refine fun x y hy => ?_
    change y < listBump w U x at hy
    rcases lt_or_ge y 0 with hy0 | hy0
    · exact Eventually.of_forall fun x' => lt_of_lt_of_le hy0 (listBump_nonneg x')
    · have hgx : listGauge w U x < 1 - y := by
        rcases lt_max_iff.1 hy with h | h <;> linarith
      obtain ⟨l, hl, hlt⟩ := exists_lt_of_listGauge_lt h1 hgx
      have hopen : IsOpen {x' : G | l.prod⁻¹ * x' ∈ U} := hU.preimage (continuous_const_mul _)
      filter_upwards [hopen.mem_nhds hl] with x' hx'
      have := listGauge_le hw hx'
      show y < max 0 (1 - listGauge w U x')
      exact lt_max_iff.2 (Or.inr (by linarith))
  refine ⟨hlsc.measurable, ⟨1, fun x => ?_⟩, K, hK, fun x hx => ?_⟩
  · rw [abs_of_nonneg (listBump_nonneg x)]
    exact listBump_le_one hw x
  · by_contra h
    exact hx (hsupp x h)

end Bost.LieQuotient.Gleason.Bootstrap
