module

public import Bost.Proper.Skeleton
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

noncomputable section
open scoped Classical NNReal
open Set

namespace Bost.Proper.Flag

variable {G : Type*} [Group G]

def level (k : ℕ) (T : Finset (Finset G)) (w : Finset G → ℝ≥0) : ℝ≥0 :=
  (T.powersetCard k).sup fun E =>
    if h : E.Nonempty then E.inf' h w else 0

omit [Group G] in
private theorem lt_level_iff {k : ℕ} {T : Finset (Finset G)} {w : Finset G → ℝ≥0}
    {a : ℝ≥0} : a < level k T w ↔
    ∃ E : Finset (Finset G), E ⊆ T ∧ E.card = k ∧ E.Nonempty ∧ ∀ F ∈ E, a < w F := by
  unfold level
  rw [Finset.lt_sup_iff]
  constructor
  · rintro ⟨E, hE, he⟩
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hE
    split at he
    · exact ⟨E, hs, hc, ‹E.Nonempty›, fun F hF => he.trans_le (Finset.inf'_le _ hF)⟩
    · exact (not_lt_zero' he).elim
  · rintro ⟨E, hs, hc, hne, he⟩
    refine ⟨E, Finset.mem_powersetCard.mpr ⟨hs, hc⟩, ?_⟩
    rw [dite_eq_left hne]
    obtain ⟨F, hF, hmin⟩ := Finset.exists_mem_eq_inf' hne w
    rw [hmin]
    exact he F hF

private theorem level_subset_zero {k : ℕ} {U T : Finset (Finset G)} (hs : U ⊆ T)
    {w : Finset G → ℝ≥0} (hw : ∀ F ∈ T, F ∉ U → w F = 0) :
    level k U w = level k T w := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨E, hE, hc, hn, he⟩ := lt_level_iff.mp h
    exact (lt_irrefl _) (lt_level_iff.mpr ⟨E, hE.trans hs, hc, hn, he⟩)
  · by_contra! h
    obtain ⟨E, hE, hc, hn, he⟩ := lt_level_iff.mp h
    have heU : E ⊆ U := by
      intro F hF
      by_contra hf
      exact not_lt_zero' (by simpa only [hw F (hE hF) hf] using he F hF)
    exact (lt_irrefl _) (lt_level_iff.mpr ⟨E, heU, hc, hn, he⟩)

omit [Group G] in
private theorem continuous_level {X : Type*} [TopologicalSpace X] (k : ℕ)
    (T : Finset (Finset G)) {w : Finset G → X → ℝ≥0} (hw : ∀ F, Continuous (w F)) :
    Continuous fun x => level k T (fun F => w F x) := by
  unfold level
  refine Continuous.finset_sup_apply fun E _ => ?_
  by_cases h : E.Nonempty
  · simp only [dite_eq_left h]
    exact Continuous.finset_inf'_apply h fun F _ => hw F
  · simp only [dite_eq_right h]
    exact continuous_const

def extendedWeight (x : Simplex G) (F : Finset G) : ℝ≥0 :=
  ⟨(Layers.ofSimplex x).barycentric.weight F, (Layers.ofSimplex x).barycentric.nn F⟩

theorem continuous_extendedWeight (F : Finset G) :
    Continuous fun x : Simplex G => extendedWeight x F :=
  (continuous_const.mul (continuous_activeWeight F)).subtype_mk _

theorem extendedWeight_zero (x : Simplex G) {F : Finset G} (h : F ∉ (activeFlag x).sets) :
    extendedWeight x F = 0 :=
  Subtype.ext ((Layers.ofSimplex x).barycentric.zero _ h)

def collarThreshold (n : ℕ) (x : Simplex G) : ℝ≥0 :=
  level (n + 1) (activeFlag x).sets (extendedWeight x)

theorem continuous_collarThreshold (n : ℕ) : Continuous (collarThreshold (G := G) n) := by
  apply Flag.quotient.continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro S
  refine (continuous_level (n + 1) S.sets (w := fun F z => extendedWeight (S.point z) F)
    (fun F => (continuous_extendedWeight F).comp S.cont_point)).congr ?_
  intro z
  exact (level_subset_zero (by rw [activeFlag_point]; exact S.active z)
    (fun F _ hf => extendedWeight_zero (S.point z) (F := F) hf)).symm

theorem collarThreshold_eq_zero {n : ℕ} {x : Simplex G} (hx : x ∈ skeleton n) :
    collarThreshold n x = 0 := by
  by_contra h
  have hp : 0 < collarThreshold n x := bot_lt_iff_ne_bot.mpr h
  obtain ⟨E, hs, hc, _, _⟩ := lt_level_iff.mp hp
  have hle : E.card ≤ n := (Finset.card_le_card hs).trans hx
  rw [hc] at hle
  exact Nat.not_succ_le_self n hle

def collarWeight (n : ℕ) (x : Simplex G) (F : Finset G) : ℝ≥0 :=
  extendedWeight x F - collarThreshold n x

theorem continuous_collarWeight (n : ℕ) (F : Finset G) :
    Continuous fun x : Simplex G => collarWeight n x F :=
  (continuous_extendedWeight F).sub (continuous_collarThreshold n)

theorem collarWeight_zero (n : ℕ) (x : Simplex G) {F : Finset G} (h : F ∉ (activeFlag x).sets) :
    collarWeight n x F = 0 := by
  rw [collarWeight, extendedWeight_zero x h, zero_tsub]

def collarMass (n : ℕ) (x : Simplex G) : ℝ :=
  ∑ F ∈ (activeFlag x).sets, (collarWeight n x F : ℝ)

theorem collarMass_nonneg (n : ℕ) (x : Simplex G) : 0 ≤ collarMass n x :=
  Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _

theorem collarMass_le_one (n : ℕ) (x : Simplex G) : collarMass n x ≤ 1 :=
  (show collarMass n x ≤ ∑ F ∈ (activeFlag x).sets, (extendedWeight x F : ℝ) from
    Finset.sum_le_sum fun _ _ => NNReal.coe_le_coe.mpr tsub_le_self).trans_eq (Layers.ofSimplex_total x)

theorem collarMass_eq_one {n : ℕ} {x : Simplex G} (hx : x ∈ skeleton n) : collarMass n x = 1 := by
  unfold collarMass collarWeight
  simp only [collarThreshold_eq_zero hx, tsub_zero]
  exact Layers.ofSimplex_total x

theorem continuous_collarMass (n : ℕ) : Continuous (collarMass (G := G) n) := by
  apply Flag.quotient.continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro S
  refine (continuous_finsetSum S.sets fun F _ =>
    (NNReal.continuous_coe.comp (continuous_collarWeight n F)).comp S.cont_point).congr ?_
  intro z
  change ∑ F ∈ S.sets, (collarWeight n (S.point z) F : ℝ) = collarMass n (S.point z)
  symm
  apply Finset.sum_subset (by rw [activeFlag_point]; exact S.active z)
  exact fun F _ hF => congrArg NNReal.toReal (collarWeight_zero n (S.point z) hF)

theorem card_collarWeight_support (n : ℕ) (x : Simplex G) :
    ((activeFlag x).sets.filter fun F => 0 < collarWeight n x F).card ≤ n := by
  by_contra! h
  obtain ⟨E, hs, hc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
  have hE : E.Nonempty := Finset.card_pos.mp (hc ▸ Nat.zero_lt_succ n)
  have ht : collarThreshold n x < level (n + 1) (activeFlag x).sets (extendedWeight x) :=
    lt_level_iff.mpr ⟨E, hs.trans (Finset.filter_subset _ _), hc, hE, fun F hF =>
      tsub_pos_iff_lt.mp (Finset.mem_filter.mp (hs hF)).2⟩
  exact (lt_irrefl _) ht

def collarLayers (n : ℕ) (x : Simplex G) : Layers G where
  sets := (activeFlag x).sets.filter fun F => 0 < collarWeight n x F
  weight F := collarWeight n x F
  pos F h := by exact_mod_cast (Finset.mem_filter.mp h).2
  zero F h := by
    by_cases hF : F ∈ (activeFlag x).sets
    · have hz : collarWeight n x F = 0 :=
        le_antisymm (not_lt.mp (fun hp => h (Finset.mem_filter.mpr ⟨hF,hp⟩))) bot_le
      exact_mod_cast hz
    · exact_mod_cast collarWeight_zero n x hF
  inhabited F h := (activeFlag x).inhabited F (Finset.mem_filter.mp h).1
  chain F hF E hE := (activeFlag x).chain F (Finset.mem_filter.mp hF).1 E (Finset.mem_filter.mp hE).1

def collarNormalized (n : ℕ) (x : {x : Simplex G // 0 < collarMass n x}) : Layers G where
  sets := (collarLayers n x.val).sets
  weight F := (collarLayers n x.val).weight F / collarMass n x.val
  pos F hF := div_pos ((collarLayers n x.val).pos F hF) x.property
  zero F hF := by rw [(collarLayers n x.val).zero F hF, zero_div]
  inhabited := (collarLayers n x.val).inhabited
  chain := (collarLayers n x.val).chain

def collarRetract (n : ℕ) (x : {x : Simplex G // 0 < collarMass n x}) : Simplex G :=
  (collarNormalized n x).normalized.toSimplex (by
    rw [← Layers.total]
    change ∑ F : ↥(collarNormalized n x).sets,
      (collarNormalized n x).normalized.barycentric.weight F.val = 1
    rw [Layers.barycentric_normalized]
    have hsum := (Finset.sum_subtype (collarLayers n x.val).sets
      (p := fun F => F ∈ (collarLayers n x.val).sets) (F := inferInstance) (fun _ => Iff.rfl)
      (collarNormalized n x).weight).symm
    refine hsum.trans ?_
    change ∑ F ∈ (collarLayers n x.val).sets,
      (collarWeight n x.val F : ℝ) / collarMass n x.val = 1
    have hmass : (∑ F ∈ (collarLayers n x.val).sets, (collarWeight n x.val F : ℝ)) =
        collarMass n x.val :=
      Finset.sum_subset (Finset.filter_subset _ _) (fun F hF h => by
        have he : collarWeight n x.val F = 0 := le_antisymm
          (not_lt.mp fun hn => h (Finset.mem_filter.mpr ⟨hF,hn⟩)) bot_le
        exact_mod_cast he)
    rw [← Finset.sum_div, hmass]
    exact div_self x.property.ne')

theorem collarRetract_mem_skeleton (n : ℕ) (x : {x : Simplex G // 0 < collarMass n x}) :
    collarRetract n x ∈ skeleton n := by
  change (Layers.ofSimplex ((collarNormalized n x).normalized.toSimplex _)).sets.card ≤ n
  rw [Layers.ofSimplex_toSimplex]
  exact card_collarWeight_support n x.val

theorem collarRetract_support (n : ℕ) (x : {x : Simplex G // 0 < collarMass n x}) :
    (collarRetract n x).val.val.support ⊆ x.val.val.val.support := by
  rw [collarRetract, Layers.toSimplex_profile, support_eq_activeVertices]
  apply Layers.supp_le
  intro F hF
  exact (activeFlag x.val).le_vertices (Finset.mem_filter.mp hF).1

theorem collarRetract_fixed (n : ℕ) (x : {x : Simplex G // 0 < collarMass n x})
    (hx : x.val ∈ skeleton n) : collarRetract n x = x.val := by
  apply Proper.val_injective
  apply Subtype.ext
  rw [collarRetract, Layers.toSimplex_profile, ← Layers.ofSimplex_profile x.val]
  congr 1
  apply Layers.barycentric_injective
  rw [Layers.barycentric_normalized]
  have hw (F : Finset G) : collarWeight n x.val F = extendedWeight x.val F := by
    rw [collarWeight, collarThreshold_eq_zero hx, tsub_zero]
  refine Layers.ext ?_ fun F => ?_
  · apply Finset.filter_true_of_mem
    intro F hF
    rw [hw]
    exact_mod_cast (Layers.ofSimplex x.val).barycentric.pos F hF
  · change (collarWeight n x.val F : ℝ) / collarMass n x.val =
      (Layers.ofSimplex x.val).barycentric.weight F
    rw [collarMass_eq_one hx, div_one, hw]
    rfl

theorem collarRetract_apply (n : ℕ) (x : {x : Simplex G // 0 < collarMass n x})
    (D : Finset G) (hD : x.val.val.val.support ⊆ (D : Set G)) (a : G) :
    (collarRetract n x).val.val a = ∑ F ∈ D.powerset,
      if a ∈ F then ((collarWeight n x.val F : ℝ) / collarMass n x.val) / F.card else 0 := by
  rw [collarRetract, Layers.toSimplex_profile]
  change (∑ F ∈ (collarLayers n x.val).sets,
      if a ∈ F then ((collarWeight n x.val F : ℝ) / collarMass n x.val) / F.card else 0) = _
  apply Finset.sum_subset
  · intro F hF
    apply Finset.mem_powerset.mpr
    have h := (Layers.ofSimplex x.val).subset_supp (Finset.mem_filter.mp hF).1
    rw [Layers.ofSimplex_profile] at h
    exact h.trans hD
  · intro F _ hF
    have h0 : (collarWeight n x.val F : ℝ) = 0 := (collarLayers n x.val).zero F hF
    simp [h0]

theorem continuous_collarRetract_comp_of_face {X : Type*} [TopologicalSpace X] (n : ℕ)
    {f : X → {x : Simplex G // 0 < collarMass n x}} (hf : Continuous fun x => (f x).val)
    (D : Finset G) (hD : ∀ x, (f x).val.val.val.support ⊆ (D : Set G)) :
    Continuous fun x => collarRetract n (f x) := by
  apply Proper.through_face (f := fun x => (collarRetract n (f x)).val) _ D
    (fun x => (collarRetract_support n (f x)).trans (hD x))
  apply EFin.continuous_mk'
  intro a
  change Continuous fun x => (collarRetract n (f x)).val.val a
  simp only [fun x => collarRetract_apply n (f x) D (hD x) a]
  apply continuous_finsetSum
  intro F _
  by_cases ha : a ∈ F
  · simp only [ite_eq_left ha]
    exact (((NNReal.continuous_coe.comp (continuous_collarWeight n F)).comp hf).div
      ((continuous_collarMass n).comp hf) (fun x => (f x).property.ne')).div_const _
  · simp only [ite_eq_right ha]
    exact continuous_const

end Bost.Proper.Flag
