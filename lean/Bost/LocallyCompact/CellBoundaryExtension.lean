module

public import Bost.Proper.SimplexCollar
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

noncomputable section
open scoped Classical
open Set Filter Topology

namespace Bost.LocallyCompact.CellBoundary

variable {ι : Type*} [Fintype ι] [Nonempty ι]

abbrev Cube (ι : Type*) := ι → Set.Icc (-1 : ℝ) 1

def boundary (ι : Type*) : Set (Cube ι) := {x | ∃ i, |(x i).val| = 1}

omit [Nonempty ι] in
theorem isClosed_boundary : IsClosed (boundary ι) := by
  have h : boundary ι = ⋃ i : ι, {x : Cube ι | |(x i).val| = 1} := by
    ext x
    simp only [boundary,mem_setOf_eq,mem_iUnion]
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_eq (continuous_subtype_val.comp (continuous_apply i)).abs continuous_const

instance : CompactSpace (boundary ι) :=
  isCompact_iff_compactSpace.mp (isClosed_boundary (ι := ι)).isCompact

def radius (x : Cube ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |(x i).val|

theorem coordinate_le_radius (x : Cube ι) (i : ι) : |(x i).val| ≤ radius x :=
  Finset.le_sup' (fun i => |(x i).val|) (Finset.mem_univ i)

theorem radius_nonneg (x : Cube ι) : 0 ≤ radius x :=
  (abs_nonneg _).trans (coordinate_le_radius x (Classical.arbitrary ι))

theorem radius_le_one (x : Cube ι) : radius x ≤ 1 :=
  Finset.sup'_le _ _ fun i _ => abs_le.mpr (x i).property

theorem continuous_radius : Continuous (radius (ι := ι)) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty
    (fun i _ => (continuous_subtype_val.comp (continuous_apply i)).abs)

theorem radius_eq_one_of_mem_boundary {x : Cube ι} (hx : x ∈ boundary ι) : radius x = 1 := by
  obtain ⟨i,hi⟩ := hx
  exact (radius_le_one x).antisymm (hi ▸ coordinate_le_radius x i)

def retract (x : {x : Cube ι // 0 < radius x}) : boundary ι := by
  let r (i : ι) : Set.Icc (-1 : ℝ) 1 :=
    ⟨(x.val i).val / radius x.val, by
      apply abs_le.mp
      rw [abs_div, abs_of_pos x.property, div_le_one x.property]
      exact coordinate_le_radius x.val i⟩
  refine ⟨r, ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => |(x.val i).val|)
  refine ⟨i,?_⟩
  change |(x.val i).val / radius x.val| = 1
  rw [abs_div, abs_of_pos x.property, ← hi]
  exact div_self x.property.ne'

theorem continuous_retract : Continuous (retract (ι := ι)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp (continuous_apply i)).comp continuous_subtype_val).div
    (continuous_radius.comp continuous_subtype_val)
    (fun (x : {x : Cube ι // 0 < radius x}) => x.property.ne')

theorem retract_fixed (x : {x : Cube ι // 0 < radius x}) (hx : x.val ∈ boundary ι) :
    (retract x).val = x.val := by
  funext i
  apply Subtype.ext
  change (x.val i).val / radius x.val = _
  rw [radius_eq_one_of_mem_boundary hx, div_one]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def extend (f : boundary ι → V) (x : Cube ι) : V :=
  if h : 0 < radius x then radius x • f (retract ⟨x,h⟩) else 0

theorem extend_boundary (f : boundary ι → V) (x : boundary ι) : extend f x.val = f x := by
  have hr := radius_eq_one_of_mem_boundary x.property
  have hx : 0 < radius x.val := hr ▸ zero_lt_one
  rw [extend, dite_eq_left hx]
  have he : retract (⟨x.val,hx⟩ : {x : Cube ι // 0 < radius x}) = x :=
    Subtype.ext (retract_fixed _ x.property)
  rw [he, hr, one_smul]

theorem norm_extend_le (f : boundary ι → V) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, ‖f x‖ ≤ M) (x : Cube ι) : ‖extend f x‖ ≤ radius x * M := by
  unfold extend
  split
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (radius_nonneg x)]
    exact mul_le_mul_of_nonneg_left (hf _) (radius_nonneg x)
  · rw [norm_zero]
    exact mul_nonneg (radius_nonneg x) hM

theorem continuous_extend {f : boundary ι → V} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, ‖f x‖ ≤ M) : Continuous (extend f) := by
  let U := {x : Cube ι | 0 < radius x}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_radius
  have he : ContinuousOn (extend f) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hw : Continuous fun x : U => radius x.val • f (retract x) :=
      (continuous_radius.comp continuous_subtype_val).smul (hf.comp continuous_retract)
    apply hw.congr
    intro x
    change radius x.val • f (retract x) = extend f x.val
    have hx : 0 < radius x.val := x.property
    rw [extend, dite_eq_left hx]
    rfl
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact he.continuousAt (hU.mem_nhds hx)
  · have h0 : radius x = 0 := le_antisymm (not_lt.mp hx) (radius_nonneg x)
    have hfx : extend f x = 0 := dite_eq_right hx
    rw [ContinuousAt, hfx]
    apply squeeze_zero_norm (fun y => norm_extend_le f hM hb y)
    have h : Continuous (fun y : Cube ι => radius y * M) := continuous_radius.mul continuous_const
    have ht := h.tendsto x
    change Tendsto (fun y : Cube ι => radius y * M) _ (𝓝 (radius x * M)) at ht
    rwa [h0, zero_mul] at ht

theorem extend_add (f h : boundary ι → V) : extend (f + h) = extend f + extend h := by
  funext x
  by_cases hx : 0 < radius x <;> simp [extend,hx,smul_add]

theorem extend_smul (a : ℝ) (f : boundary ι → V) : extend (a • f) = a • extend f := by
  funext x
  by_cases hx : 0 < radius x
  · simp [extend,hx,smul_comm (radius x) a]
  · simp [extend,hx]

def extensionL : C(boundary ι, V) →L[ℝ] C(Cube ι, V) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨extend f, continuous_extend f.continuous (norm_nonneg f) f.norm_coe_le_norm⟩
      map_add' := fun f h => ContinuousMap.ext fun x => congrFun (extend_add f h) x
      map_smul' := fun a f => ContinuousMap.ext fun x => congrFun (extend_smul a f) x }
    1 (fun f => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
      intro x
      exact (norm_extend_le f (norm_nonneg f) f.norm_coe_le_norm x).trans
        ((mul_le_mul_of_nonneg_right (radius_le_one x) (norm_nonneg f)).trans_eq (one_mul _)))

@[simp] theorem extensionL_boundary (f : C(boundary ι, V)) (x : boundary ι) :
    extensionL f x.val = f x := extend_boundary f x

end Bost.LocallyCompact.CellBoundary
