module

public import Bost.Proper.Action

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.Proper.Layers

variable {G H : Type*}

theorem profile_eq_sum_iff (u : Layers G) (a : G) :
    u.profile a = ∑ F ∈ u.sets, u.weight F ↔ ∀ F ∈ u.sets, a ∈ F := by
  constructor
  · intro h F hF
    by_contra ha
    have he : u.profile a < ∑ E ∈ u.sets, u.weight E := by
      apply Finset.sum_lt_sum
      · intro E _
        split <;> simp [u.nn]
      · exact ⟨F, hF, by simpa [ha] using u.pos F hF⟩
    exact he.ne h
  · intro h
    exact Finset.sum_congr rfl fun F hF => ite_eq_left (h F hF)

theorem profile_le_sum (u : Layers G) (a : G) :
    u.profile a ≤ ∑ F ∈ u.sets, u.weight F := by
  apply Finset.sum_le_sum
  intro F _
  split <;> simp [u.nn]

theorem profile_eq_iff (u : Layers G) (a b : G) :
    u.profile a = u.profile b ↔ ∀ F ∈ u.sets, (a ∈ F ↔ b ∈ F) := by
  have lt_of_mem {a b : G} {F : Finset G} (hF : F ∈ u.sets) (ha : a ∈ F) (hb : b ∉ F) :
      u.profile b < u.profile a := by
    apply Finset.sum_lt_sum
    · intro E hE
      by_cases hbe : b ∈ E
      · have hae : a ∈ E := (u.chain F hF E hE).elim (fun h => h ha) fun h => (hb (h hbe)).elim
        simp [hae, hbe]
      · simp [hbe, ite_nonneg, u.nn]
    · exact ⟨F, hF, by simpa [ha, hb] using u.pos F hF⟩
  constructor
  · intro e F hF
    exact ⟨fun ha => by_contra fun hb => (lt_of_mem hF ha hb).ne e.symm,
      fun hb => by_contra fun ha => (lt_of_mem hF hb ha).ne e⟩
  · intro h
    exact Finset.sum_congr rfl fun F hF => by simp only [h F hF]

def barycentric (u : Layers G) : Layers G where
  sets := u.sets
  weight F := (F.card : ℝ) * u.weight F
  pos F hF := mul_pos (Nat.cast_pos.mpr (u.inhabited F hF).card_pos) (u.pos F hF)
  zero F hF := by rw [u.zero F hF, mul_zero]
  inhabited := u.inhabited
  chain := u.chain

theorem barycentric_injective : Function.Injective (barycentric (G := G)) := by
  intro u v h
  have hs := congrArg (fun L : Layers G => L.sets) h
  change u.sets = v.sets at hs
  apply ext hs
  intro F
  by_cases hF : F ∈ u.sets
  · have hc : (F.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (u.inhabited F hF).card_pos).ne'
    exact mul_left_cancel₀ hc (congrArg (fun L : Layers G => L.weight F) h)
  · rw [u.zero F hF, v.zero F (hs ▸ hF)]

def normalized (u : Layers G) : Layers G where
  sets := u.sets
  weight F := u.weight F / F.card
  pos F hF := div_pos (u.pos F hF) (Nat.cast_pos.mpr (u.inhabited F hF).card_pos)
  zero F hF := by rw [u.zero F hF, zero_div]
  inhabited := u.inhabited
  chain := u.chain

@[simp] theorem barycentric_normalized (u : Layers G) : u.normalized.barycentric = u := by
  refine ext (u := u.normalized.barycentric) (v := u) rfl fun F => ?_
  change (F.card : ℝ) * (u.weight F / F.card) = u.weight F
  by_cases h : F ∈ u.sets
  · exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (u.inhabited F h).card_pos).ne'
  · rw [u.zero F h, zero_div, mul_zero]

def relabel (u : Layers G) (e : G ≃ H) : Layers H where
  sets := u.sets.map e.finsetCongr.toEmbedding
  weight F := u.weight (e.finsetCongr.symm F)
  pos F hF := u.pos _ (Finset.mem_map_equiv.mp hF)
  zero F hF := u.zero _ (mt Finset.mem_map_equiv.mpr hF)
  inhabited F hF := by
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp hF
    exact (u.inhabited D hD).map
  chain E hE F hF := by
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp hE
    obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hF
    exact (u.chain D hD C hC).imp Finset.map_subset_map.mpr Finset.map_subset_map.mpr

theorem relabel_profile (u : Layers G) (e : G ≃ H) (a : H) :
    (u.relabel e).profile a = u.profile (e.symm a) := by
  simp only [profile, relabel, Finset.sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro F _
  change (if a ∈ F.map e.toEmbedding then u.weight F else 0) = _
  have hm : a ∈ F.map e.toEmbedding ↔ e.symm a ∈ F := Finset.mem_map_equiv
  by_cases h : e.symm a ∈ F
  · simp only [ite_eq_left (hm.mpr h), ite_eq_left h]
  · simp only [ite_eq_right (mt hm.mp h), ite_eq_right h]

theorem barycentric_relabel (u : Layers G) (e : G ≃ H) :
    (u.relabel e).barycentric = u.barycentric.relabel e := by
  refine ext (u := (u.relabel e).barycentric) (v := u.barycentric.relabel e) rfl ?_
  intro F
  obtain ⟨D, rfl⟩ := e.finsetCongr.surjective F
  change ((D.map e.toEmbedding).card : ℝ) * u.weight (e.finsetCongr.symm (e.finsetCongr D)) =
    ((e.finsetCongr.symm (e.finsetCongr D)).card : ℝ) * u.weight (e.finsetCongr.symm (e.finsetCongr D))
  rw [Equiv.symm_apply_apply, Finset.card_map]

def project (u : Layers G) (r : Finset G → Finset H) (hr : Monotone r)
    (hne : ∀ F ∈ u.sets, (r F).Nonempty) : Layers H where
  sets := u.sets.image r
  weight E := ∑ F ∈ u.sets.filter (fun F => r F = E), u.weight F
  pos E hE := by
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
    exact Finset.sum_pos' (fun D _ => u.nn D) ⟨F, Finset.mem_filter.mpr ⟨hF, rfl⟩, u.pos F hF⟩
  zero E hE := Finset.sum_eq_zero fun F hF =>
    (hE (Finset.mem_image.mpr ⟨F, (Finset.mem_filter.mp hF).1, (Finset.mem_filter.mp hF).2⟩)).elim
  inhabited E hE := by
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
    exact hne F hF
  chain E hE D hD := by
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
    exact (u.chain F hF C hC).imp (fun h => hr h) fun h => hr h

theorem project_profile (u : Layers G) (r : Finset G → Finset H) (hr : Monotone r)
    (hne : ∀ F ∈ u.sets, (r F).Nonempty) (a : H) :
    (u.project r hr hne).profile a = ∑ F ∈ u.sets, if a ∈ r F then u.weight F else 0 := by
  rw [profile, ← Finset.sum_fiberwise_of_maps_to
    (t := u.sets.image r) (fun F => Finset.mem_image_of_mem r) (fun F => if a ∈ r F then u.weight F else 0)]
  apply Finset.sum_congr rfl
  intro E _
  change (if a ∈ E then ∑ F ∈ u.sets.filter (fun F => r F = E), u.weight F else 0) = _
  by_cases ha : a ∈ E
  · rw [ite_eq_left ha]
    exact Finset.sum_congr rfl fun F hF => by rw [(Finset.mem_filter.mp hF).2, ite_eq_left ha]
  · rw [ite_eq_right ha]
    symm
    exact Finset.sum_eq_zero fun F hF => by rw [(Finset.mem_filter.mp hF).2, ite_eq_right ha]

theorem project_sum (u : Layers G) (r : Finset G → Finset H) (hr : Monotone r)
    (hne : ∀ F ∈ u.sets, (r F).Nonempty) :
    ∑ E ∈ (u.project r hr hne).sets, (u.project r hr hne).weight E = ∑ F ∈ u.sets, u.weight F :=
  Finset.sum_fiberwise_of_maps_to (t := u.sets.image r) (fun _ => Finset.mem_image_of_mem r) u.weight

theorem normalized_project_profile (u : Layers G) (r : Finset G → Finset H) (hr : Monotone r)
    (hne : ∀ F ∈ u.sets, (r F).Nonempty) (a : H) :
    (u.project r hr hne).normalized.profile a =
      ∑ F ∈ u.sets, if a ∈ r F then u.weight F / (r F).card else 0 := by
  rw [profile, ← Finset.sum_fiberwise_of_maps_to (t := u.sets.image r)
    (fun _ => Finset.mem_image_of_mem r) (fun F => if a ∈ r F then u.weight F / (r F).card else 0)]
  apply Finset.sum_congr rfl
  intro E _
  change (if a ∈ E then (∑ F ∈ u.sets.filter (fun F => r F = E), u.weight F) / E.card else 0) = _
  by_cases ha : a ∈ E
  · rw [ite_eq_left ha, Finset.sum_div]
    exact Finset.sum_congr rfl fun F hF => by rw [(Finset.mem_filter.mp hF).2, ite_eq_left ha]
  · rw [ite_eq_right ha]
    symm
    exact Finset.sum_eq_zero fun F hF => by rw [(Finset.mem_filter.mp hF).2, ite_eq_right ha]

variable {ι : Type*}

def fiber (i : ι) (F : Finset (ι × G)) : Finset G :=
  (F.filter fun p => p.1 = i).image Prod.snd

@[simp] theorem mem_fiber (i : ι) (F : Finset (ι × G)) (a : G) :
    a ∈ fiber i F ↔ (i, a) ∈ F := by
  simp only [fiber, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨j, b, ⟨h, rfl⟩, rfl⟩
    exact h
  · exact fun h => ⟨i, a, ⟨h, rfl⟩, rfl⟩

theorem monotone_fiber (i : ι) : Monotone (fiber (G := G) i) := by
  intro F E h a
  simpa only [mem_fiber] using @h (i, a)

theorem fiber_profile (u : Layers (ι × G)) (i : ι)
    (hne : ∀ F ∈ u.sets, (fiber i F).Nonempty) (a : G) :
    (u.project (fiber i) (monotone_fiber i) hne).profile a = u.profile (i, a) := by
  rw [project_profile, profile]
  apply Finset.sum_congr rfl
  intro F _
  by_cases h : (i, a) ∈ F
  · simp [h]
  · simp [h]

end Bost.Proper.Layers
