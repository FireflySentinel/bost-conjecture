module

public import Bost.Proper.Flag

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.Proper.SimplexCollar

variable {ι : Type*} [Fintype ι] [Nonempty ι]

abbrev Points (ι : Type*) [Fintype ι] := {x : ι → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

def boundary (ι : Type*) [Fintype ι] : Set (Points ι) := {x | ∃ i, x.val i = 0}

def minimum (x : Points ι) : ℝ := Finset.univ.inf' Finset.univ_nonempty x.val

theorem minimum_le (x : Points ι) (i : ι) : minimum x ≤ x.val i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem exists_eq_minimum (x : Points ι) : ∃ i, x.val i = minimum x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x.val
  exact ⟨i, hi.symm⟩

theorem minimum_nonneg (x : Points ι) : 0 ≤ minimum x := by
  obtain ⟨i, h⟩ := exists_eq_minimum x
  rw [← h]
  exact x.property.1 i

theorem continuous_minimum : Continuous (minimum (ι := ι)) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ => (continuous_apply i).comp continuous_subtype_val

theorem minimum_eq_zero_iff (x : Points ι) : minimum x = 0 ↔ x ∈ boundary ι := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_minimum x
    exact ⟨i, hi.trans h⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm ((minimum_le x i).trans_eq hi) (minimum_nonneg x)

def radialMass (x : Points ι) : ℝ := 1 - (Fintype.card ι : ℝ) * minimum x

theorem radialMass_eq_sum (x : Points ι) : radialMass x = ∑ i, (x.val i - minimum x) := by
  rw [Finset.sum_sub_distrib, x.property.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

theorem continuous_radialMass : Continuous (radialMass (ι := ι)) :=
  continuous_const.sub (continuous_const.mul continuous_minimum)

theorem radialMass_nonneg (x : Points ι) : 0 ≤ radialMass x := by
  rw [radialMass_eq_sum]
  exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (minimum_le x i)

theorem radialMass_le_one (x : Points ι) : radialMass x ≤ 1 :=
  sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (minimum_nonneg _))

def retract (x : {x : Points ι // 0 < radialMass x}) : boundary ι := by
  refine ⟨⟨fun i => (x.val.val i - minimum x.val) / radialMass x.val, ?_, ?_⟩, ?_⟩
  · exact fun i => div_nonneg (sub_nonneg.mpr (minimum_le _ _)) x.property.le
  · rw [← Finset.sum_div, ← radialMass_eq_sum, div_self x.property.ne']
  · obtain ⟨i, hi⟩ := exists_eq_minimum x.val
    exact ⟨i, by simp [hi]⟩

theorem continuous_retract : Continuous (retract (ι := ι)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hc := ((continuous_apply i).comp continuous_subtype_val).sub continuous_minimum
  exact (hc.comp continuous_subtype_val).div (continuous_radialMass.comp continuous_subtype_val)
    (fun x => x.property.ne')

theorem retract_fixed (x : {x : Points ι // 0 < radialMass x}) (hx : x.val ∈ boundary ι) :
    (retract x).val = x.val := by
  have he := (minimum_eq_zero_iff _).mpr hx
  apply Subtype.ext
  funext i
  change (x.val.val i - minimum x.val) / radialMass x.val = x.val.val i
  simp [radialMass, he]

section Extension

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def weightedExtension (f : boundary ι → V) (x : Points ι) : V :=
  if h : 0 < radialMass x then radialMass x • f (retract ⟨x, h⟩) else 0

theorem weightedExtension_boundary (f : boundary ι → V) (x : boundary ι) :
    weightedExtension f x.val = f x := by
  have hm : radialMass x.val = 1 := by simp [radialMass, (minimum_eq_zero_iff _).mpr x.property]
  have h : 0 < radialMass x.val := by rw [hm]; exact zero_lt_one
  rw [weightedExtension, dite_eq_left h, hm, one_smul]
  exact congrArg f (Subtype.ext (retract_fixed ⟨x.val, h⟩ x.property))

theorem norm_weightedExtension_le (f : boundary ι → V) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ z, ‖f z‖ ≤ M) (x : Points ι) :
    ‖weightedExtension f x‖ ≤ radialMass x * M := by
  unfold weightedExtension
  split
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (radialMass_nonneg x)]
    exact mul_le_mul_of_nonneg_left (hf _) (radialMass_nonneg x)
  · rw [norm_zero]
    exact mul_nonneg (radialMass_nonneg x) hM

theorem continuous_weightedExtension {f : boundary ι → V} (hf : Continuous f) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ z, ‖f z‖ ≤ M) : Continuous (weightedExtension f) := by
  let U := {x : Points ι | 0 < radialMass x}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_radialMass
  have he : ContinuousOn (weightedExtension f) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous fun x : U => radialMass x.val • f (retract x) :=
      (continuous_radialMass.comp continuous_subtype_val).smul (hf.comp continuous_retract)
    refine hcont.congr ?_
    intro x
    change radialMass x.val • f (retract x) = weightedExtension f x.val
    have hx : 0 < radialMass x.val := x.property
    rw [weightedExtension, dite_eq_left hx]
    rfl
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact he.continuousAt (hU.mem_nhds hx)
  · have h0 : radialMass x = 0 := le_antisymm (not_lt.mp hx) (radialMass_nonneg x)
    have hfx : weightedExtension f x = 0 := dite_eq_right hx
    rw [ContinuousAt, hfx]
    apply squeeze_zero_norm (fun y => norm_weightedExtension_le f hM hb y)
    have h : Continuous (fun y : Points ι => radialMass y * M) :=
      continuous_radialMass.mul continuous_const
    have ht := h.tendsto x
    change Filter.Tendsto (fun y : Points ι => radialMass y * M) _ (nhds (radialMass x * M)) at ht
    rwa [h0, zero_mul] at ht

end Extension

section Relabel

variable {κ : Type*} [Fintype κ] [Nonempty κ]

def permute (e : ι ≃ κ) (x : Points ι) : Points κ :=
  ⟨x.val ∘ e.symm, fun _ => x.property.1 _, (e.symm.sum_comp x.val).trans x.property.2⟩

@[simp] theorem minimum_permute (e : ι ≃ κ) (x : Points ι) : minimum (permute e x) = minimum x := by
  obtain ⟨i, hi⟩ := exists_eq_minimum x
  obtain ⟨j, hj⟩ := exists_eq_minimum (permute e x)
  apply le_antisymm
  · calc
      minimum (permute e x) ≤ (permute e x).val (e i) := minimum_le _ _
      _ = minimum x := by simp [permute, hi]
  · exact (minimum_le x (e.symm j)).trans_eq hj

@[simp] theorem radialMass_permute (e : ι ≃ κ) (x : Points ι) :
    radialMass (permute e x) = radialMass x := by
  rw [radialMass, radialMass, ← Fintype.card_congr e, minimum_permute]

theorem permute_mem_boundary (e : ι ≃ κ) {x : Points ι} (hx : x ∈ boundary ι) : permute e x ∈ boundary κ := by
  rw [← minimum_eq_zero_iff, minimum_permute, minimum_eq_zero_iff]
  exact hx

theorem retract_permute (e : ι ≃ κ) (x : {x : Points ι // 0 < radialMass x}) :
    (retract ⟨permute e x.val, by simpa only [radialMass_permute] using x.property⟩).val =
      permute e (retract x).val := by
  apply Subtype.ext
  funext j
  change ((permute e x.val).val j - minimum (permute e x.val)) / radialMass (permute e x.val) =
    (x.val.val (e.symm j) - minimum x.val) / radialMass x.val
  rw [minimum_permute, radialMass_permute]
  rfl

end Relabel

end Bost.Proper.SimplexCollar
