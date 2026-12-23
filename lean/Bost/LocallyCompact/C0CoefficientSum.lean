module

public import Bost.CrossedProduct.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical ENNReal

namespace Bost.LocallyCompact

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type*} {A : ι → Type*}
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)]
    [∀ i, IsScalarTower 𝕜 (A i) (A i)] [∀ i, SMulCommClass 𝕜 (A i) (A i)]

def finiteCoefficientSections (s : Finset ι) : NonUnitalSubalgebra 𝕜 (lp A ∞) where
  carrier := {x | ∀ i ∉ s, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {x y} hx hy i hi := by
    change x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  mul_mem' {x y} hx hy i hi := by
    change x i * y i = 0
    rw [hx i hi, zero_mul]
  smul_mem' a x hx i hi := by
    change a • x i = 0
    rw [hx i hi, smul_zero]

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem finiteCoefficientSections_mono : Monotone (finiteCoefficientSections (𝕜 := 𝕜) (A := A)) :=
  fun _ _ h _ hx i hi => hx i (fun hj => hi (h hj))

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem isClosed_finiteCoefficientSections (s : Finset ι) :
    IsClosed (finiteCoefficientSections (𝕜 := 𝕜) (A := A) s : Set (lp A ∞)) := by
  change IsClosed {x : lp A ∞ | ∀ i ∉ s, x i = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro hi
  exact isClosed_eq (lp.evalCLM 𝕜 A ∞ i).continuous continuous_const

def finitelySupportedCoefficients : NonUnitalSubalgebra 𝕜 (lp A ∞) where
  carrier := {x | ∃ s : Finset ι, x ∈ finiteCoefficientSections (𝕜 := 𝕜) s}
  zero_mem' := ⟨∅, (finiteCoefficientSections (𝕜 := 𝕜) _).zero_mem⟩
  add_mem' := by
    rintro x y ⟨s, hx⟩ ⟨t, hy⟩
    exact ⟨s ∪ t, (finiteCoefficientSections (𝕜 := 𝕜) _).add_mem
      (finiteCoefficientSections_mono (𝕜 := 𝕜) Finset.subset_union_left hx)
      (finiteCoefficientSections_mono (𝕜 := 𝕜) Finset.subset_union_right hy)⟩
  mul_mem' := by
    rintro x y ⟨s, hx⟩ ⟨t, hy⟩
    exact ⟨s ∪ t, (finiteCoefficientSections (𝕜 := 𝕜) _).mul_mem
      (finiteCoefficientSections_mono (𝕜 := 𝕜) Finset.subset_union_left hx)
      (finiteCoefficientSections_mono (𝕜 := 𝕜) Finset.subset_union_right hy)⟩
  smul_mem' a x := by
    rintro ⟨s, hx⟩
    exact ⟨s, (finiteCoefficientSections s).smul_mem a hx⟩

def c0CoefficientSum : NonUnitalSubalgebra 𝕜 (lp A ∞) :=
  (finitelySupportedCoefficients (𝕜 := 𝕜) (A := A)).topologicalClosure

local notation "C" => c0CoefficientSum (𝕜 := 𝕜) (A := A)

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem isClosed_c0CoefficientSum : IsClosed (C : Set (lp A ∞)) := isClosed_closure

instance [∀ i, CompleteSpace (A i)] : CompleteSpace ↥C :=
  (isClosed_c0CoefficientSum (𝕜 := 𝕜) (A := A)).completeSpace_coe

def c0CoefficientStage (s : Finset ι) : NonUnitalSubalgebra 𝕜 ↥C :=
  (finiteCoefficientSections s).comap (NonUnitalSubalgebraClass.subtype C)

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem isClosed_c0CoefficientStage (s : Finset ι) :
    IsClosed (c0CoefficientStage (𝕜 := 𝕜) (A := A) s : Set ↥C) :=
  (isClosed_finiteCoefficientSections (𝕜 := 𝕜) (A := A) s).preimage continuous_subtype_val

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem c0CoefficientStage_mono : Monotone (c0CoefficientStage (𝕜 := 𝕜) (A := A)) :=
  fun _ _ h _ hx => finiteCoefficientSections_mono (𝕜 := 𝕜) h hx

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem dense_iUnion_c0CoefficientStage : Dense (⋃ s, (c0CoefficientStage (𝕜 := 𝕜) (A := A) s : Set ↥C)) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hx : x.val ∈ closure (finitelySupportedCoefficients (𝕜 := 𝕜) (A := A) : Set (lp A ∞)) :=
    x.property
  obtain ⟨y, hy, hDist⟩ := Metric.mem_closure_iff.mp hx ε hε
  have hys : ∃ s, y ∈ finiteCoefficientSections (𝕜 := 𝕜) s := hy
  obtain ⟨s, hs⟩ := hys
  exact ⟨⟨y, subset_closure hy⟩, mem_iUnion.mpr ⟨s, hs⟩, hDist⟩

def c0CoefficientSingle (i : ι) (a : A i) : C := by
  refine ⟨lp.single ∞ i a, subset_closure ?_⟩
  change ∃ s, lp.single ∞ i a ∈ finiteCoefficientSections (𝕜 := 𝕜) s
  exact ⟨{i}, fun j hj => lp.single_apply_ne _ _ _ (fun h => hj (Finset.mem_singleton.mpr h))⟩

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
@[simp] theorem c0CoefficientSingle_val (i : ι) (a : A i) :
    (c0CoefficientSingle (𝕜 := 𝕜) i a).val = lp.single ∞ i a := rfl

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem continuous_c0CoefficientSingle (i : ι) :
    Continuous (c0CoefficientSingle (𝕜 := 𝕜) (A := A) i) :=
  ((lp.singleContinuousLinearMap 𝕜 A ∞ i).continuous).subtype_mk _

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem c0CoefficientStage_eq_sum {s : Finset ι} (x : C) (hx : x ∈ c0CoefficientStage s) :
    x = ∑ i ∈ s, c0CoefficientSingle (𝕜 := 𝕜) i (x.val i) := by
  apply Subtype.ext
  rw [show (∑ k ∈ s, c0CoefficientSingle (𝕜 := 𝕜) k (x.val k) : C).val =
    ∑ k ∈ s, lp.single ∞ k (x.val k) from
      map_sum (NonUnitalSubalgebraClass.subtype C) (fun k => c0CoefficientSingle (𝕜 := 𝕜) k (x.val k)) s]
  apply lp.ext
  funext i
  rw [lp.coeFn_sum]
  by_cases hi : i ∈ s
  · rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i hi]
    · exact (lp.single_apply_self _ _ _).symm
    · intro j _ hji
      exact lp.single_apply_ne _ _ _ (Ne.symm hji)
  · have hxi : x.val i = 0 := hx i hi
    rw [hxi, Finset.sum_apply, Finset.sum_eq_zero]
    exact fun j hj => lp.single_apply_ne _ _ _ (fun h => hi (h.symm ▸ hj))

def boundedTruncate (s : Finset ι) (x : lp A ∞) : lp A ∞ :=
  ⟨fun i => if i ∈ s then x i else 0, memℓp_infty_iff.mpr ⟨‖x‖, by
    rintro _ ⟨i, rfl⟩
    by_cases h : i ∈ s
    · simpa only [ite_eq_left h] using lp.norm_apply_le_norm ENNReal.top_ne_zero x i
    · simpa only [ite_eq_right h, norm_zero] using norm_nonneg x⟩⟩

def c0CoefficientTruncate (s : Finset ι) : ↥C →ₙₐ[𝕜] ↥C where
  toFun x := ⟨boundedTruncate s x.val, subset_closure
    ⟨s, fun i hi => (ite_eq_right hi : (if i ∈ s then x.val i else 0) = 0)⟩⟩
  map_zero' := Subtype.ext (lp.ext (funext fun i => by simp [boundedTruncate]))
  map_add' x y := Subtype.ext (lp.ext (funext fun i => by
    change (if i ∈ s then x.val i + y.val i else 0) =
      (if i ∈ s then x.val i else 0) + (if i ∈ s then y.val i else 0)
    by_cases h : i ∈ s <;> simp [h]))
  map_mul' x y := Subtype.ext (lp.ext (funext fun i => by
    by_cases h : i ∈ s <;> simp [boundedTruncate, h]))
  map_smul' a x := Subtype.ext (lp.ext (funext fun i => by
    by_cases h : i ∈ s <;> simp [boundedTruncate, h]))

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
@[simp] theorem c0CoefficientTruncate_apply (s : Finset ι) (x : C) (i : ι) :
    (c0CoefficientTruncate s x).val i = if i ∈ s then x.val i else 0 := rfl

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem norm_c0CoefficientTruncate_le (s : Finset ι) (x : C) :
    ‖c0CoefficientTruncate s x‖ ≤ ‖x‖ := by
  change ‖(c0CoefficientTruncate s x).val‖ ≤ ‖x‖
  apply lp.norm_le_of_forall_le (norm_nonneg x)
  intro i
  rw [c0CoefficientTruncate_apply]
  by_cases h : i ∈ s
  · rw [ite_eq_left h]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ _
  · rw [ite_eq_right h, norm_zero]
    exact norm_nonneg x

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem continuous_c0CoefficientTruncate (s : Finset ι) :
    Continuous (c0CoefficientTruncate (𝕜 := 𝕜) (A := A) s) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun x => by
    simpa only [one_mul] using norm_c0CoefficientTruncate_le s x)

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem c0CoefficientTruncate_eq_self {s : Finset ι} {x : C} (hx : x ∈ c0CoefficientStage s) :
    c0CoefficientTruncate s x = x := by
  apply Subtype.ext
  apply lp.ext
  funext i
  rw [c0CoefficientTruncate_apply]
  by_cases h : i ∈ s
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, show x.val i = 0 from hx i h]

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem range_c0CoefficientTruncate (s : Finset ι) :
    (c0CoefficientTruncate (𝕜 := 𝕜) (A := A) s).range = c0CoefficientStage s := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ i hi
    change (c0CoefficientTruncate s y).val i = 0
    rw [c0CoefficientTruncate_apply, ite_eq_right hi]
  · exact fun hx => ⟨x, c0CoefficientTruncate_eq_self hx⟩

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem c0CoefficientTruncate_comp {s t : Finset ι} (h : s ⊆ t) :
    (c0CoefficientTruncate (𝕜 := 𝕜) (A := A) t).comp (c0CoefficientTruncate s) =
      c0CoefficientTruncate s := by
  apply NonUnitalAlgHom.ext
  intro x
  apply c0CoefficientTruncate_eq_self
  apply c0CoefficientStage_mono h
  rw [← range_c0CoefficientTruncate]
  exact (c0CoefficientTruncate s).mem_range_self x

end Bost.LocallyCompact
