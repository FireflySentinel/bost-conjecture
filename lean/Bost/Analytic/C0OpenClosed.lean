module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization

@[expose] public section

noncomputable section

open scoped ZeroAtInfty Topology
open Set Filter Topology ZeroAtInftyContinuousMap

namespace Bost.Analytic

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  {A : Type*} [NormedAddCommGroup A]

theorem isCompact_c0_superlevel (f : C₀(X, A)) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {x | ε ≤ ‖f x‖} := by
  have h : {x : X | ‖f x‖ < ε} ∈ cocompact X := by
    change ∀ᶠ x in cocompact X, ‖f x‖ < ε
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp (zero_at_infty f) ε hε)
  obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp h
  refine hK.of_isClosed_subset (isClosed_le continuous_const f.continuous.norm) ?_
  intro x hx
  by_contra hxK
  exact (not_lt.mpr (show ε ≤ ‖f x‖ from hx)) (show ‖f x‖ < ε from hsub hxK)

variable {U : Set X} [T2Space X]

def extendZeroC0 (hU : IsOpen U) (f : C₀(U, A)) : C₀(X, A) := by
  classical
  let g (x : X) := if hx : x ∈ U then f ⟨x,hx⟩ else 0
  refine ⟨⟨g, ?_⟩, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · have hg : ContinuousOn g U := continuousOn_iff_continuous_domRestrict.mpr
        (f.continuous.congr fun y => (show g y.val = f y from dite_eq_left y.property).symm)
      exact hg.continuousAt (hU.mem_nhds hx)
    · have hzero : g x = 0 := dite_eq_right hx
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      let K : Set X := Subtype.val '' {y : U | ε ≤ ‖f y‖}
      have hK : IsCompact K := (isCompact_c0_superlevel f hε).image continuous_subtype_val
      have hKx : x ∈ Kᶜ := fun ⟨y,_,hy⟩ => hx (hy ▸ y.property)
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hKx] with y hy
      rw [hzero, dist_zero_right]
      by_cases h : y ∈ U
      · rw [show g y = f ⟨y,h⟩ from dite_eq_left h]
        exact lt_of_not_ge fun hn => hy ⟨⟨y,h⟩,hn,rfl⟩
      · simp [g, h, hε]
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    let K : Set X := Subtype.val '' {y : U | ε ≤ ‖f y‖}
    have hK : IsCompact K := (isCompact_c0_superlevel f hε).image continuous_subtype_val
    filter_upwards [hK.compl_mem_cocompact] with y hy
    rw [dist_zero_right]
    by_cases h : y ∈ U
    · rw [show g y = f ⟨y,h⟩ from dite_eq_left h]
      exact lt_of_not_ge fun hn => hy ⟨⟨y,h⟩,hn,rfl⟩
    · simp [g, h, hε]

@[simp] theorem extendZeroC0_apply_of_mem (hU : IsOpen U) (f : C₀(U, A)) (x : X) (hx : x ∈ U) :
    extendZeroC0 hU f x = f ⟨x,hx⟩ := dite_eq_left hx

@[simp] theorem extendZeroC0_apply_of_notMem (hU : IsOpen U) (f : C₀(U, A)) (x : X) (hx : x ∉ U) :
    extendZeroC0 hU f x = 0 := dite_eq_right hx

theorem extendZeroC0_injective (hU : IsOpen U) : Function.Injective (extendZeroC0 (A := A) hU) := by
  intro f g h
  ext x
  have he := congrArg (fun w : C₀(X, A) => w x.val) h
  simpa only [extendZeroC0_apply_of_mem hU _ _ x.property] using he

def restrictSupportedC0 (f : C₀(X, A)) (hf : ∀ x ∉ U, f x = 0) : C₀(U, A) where
  toFun x := f x.val
  continuous_toFun := f.continuous.comp continuous_subtype_val
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let K : Set U := {x | ε ≤ ‖f x.val‖}
    have hImage : Subtype.val '' K = {x | ε ≤ ‖f x‖} := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hx
        have hxU : x ∈ U := by
          by_contra hn
          exact (not_le_of_gt hε) (by simpa only [mem_ofPred_eq, hf x hn, norm_zero] using hx)
        exact ⟨⟨x,hxU⟩,hx,rfl⟩
    have hK : IsCompact K := IsEmbedding.subtypeVal.isCompact_iff.mpr
      (hImage ▸ isCompact_c0_superlevel f hε)
    filter_upwards [hK.compl_mem_cocompact] with x hx
    rw [dist_zero_right]
    exact lt_of_not_ge hx

@[simp] theorem extendZeroC0_restrictSupportedC0 (hU : IsOpen U)
    (f : C₀(X, A)) (hf : ∀ x ∉ U, f x = 0) :
    extendZeroC0 hU (restrictSupportedC0 f hf) = f := by
  ext x
  by_cases hx : x ∈ U
  · exact extendZeroC0_apply_of_mem hU _ _ hx
  · rw [extendZeroC0_apply_of_notMem hU _ _ hx, hf x hx]

variable {𝕜 : Type*} [RCLike 𝕜]

def extendZeroC0Hom (hU : IsOpen U) : C₀(U, 𝕜) →ₙₐ[𝕜] C₀(X, 𝕜) where
  toFun := extendZeroC0 hU
  map_zero' := by ext x; by_cases hx : x ∈ U <;> simp [hx]
  map_add' f g := by ext x; by_cases hx : x ∈ U <;> simp [hx]
  map_mul' f g := by ext x; by_cases hx : x ∈ U <;> simp [hx]
  map_smul' a f := by ext x; by_cases hx : x ∈ U <;> simp [hx]

def restrictClosedC0Hom {e : Z → X} (he : IsClosedEmbedding e) : C₀(X, 𝕜) →ₙₐ[𝕜] C₀(Z, 𝕜) :=
  compNonUnitalAlgHom (⟨⟨e,he.continuous⟩, he.tendsto_cocompact⟩ : CocompactMap Z X)

omit [T2Space X] in
@[simp] theorem restrictClosedC0Hom_apply {e : Z → X} (he : IsClosedEmbedding e)
    (f : C₀(X, 𝕜)) (x : Z) : restrictClosedC0Hom he f x = f (e x) := rfl

theorem mem_extendZeroC0Hom_range_iff {e : Z → X} (he : IsClosedEmbedding e)
    (f : C₀(X, 𝕜)) :
    f ∈ Set.range (extendZeroC0Hom (𝕜 := 𝕜) he.isClosed_range.isOpen_compl) ↔
      restrictClosedC0Hom he f = 0 := by
  constructor
  · rintro ⟨g,rfl⟩
    ext z
    exact extendZeroC0_apply_of_notMem he.isClosed_range.isOpen_compl g (e z) (by simp)
  · intro h
    have hf (x : X) (hx : x ∉ (range e)ᶜ) : f x = 0 := by
      obtain ⟨z,rfl⟩ := (not_not.mp hx : x ∈ range e)
      exact congrArg (fun k : C₀(Z, 𝕜) => k z) h
    exact ⟨restrictSupportedC0 f hf, extendZeroC0_restrictSupportedC0 he.isClosed_range.isOpen_compl f hf⟩

theorem restrictClosedC0Hom_surjective [T2Space Z] [LocallyCompactSpace X]
    {e : Z → X} (he : IsClosedEmbedding e) :
    Function.Surjective (restrictClosedC0Hom (𝕜 := 𝕜) he) := by
  intro f
  let k := OnePoint.map e
  have hk : Continuous k := OnePoint.continuous_map he.continuous
    (by simpa only [coclosedCompact_eq_cocompact] using he.tendsto_cocompact)
  have hki : Function.Injective k := Option.map_injective he.injective
  obtain ⟨g, hg⟩ := f.toOnePoint.exists_extension' (hk.isClosedEmbedding hki)
  have hzero : g OnePoint.infty = 0 := congrFun hg OnePoint.infty
  refine ⟨g.toZeroAtInfty, ?_⟩
  ext x
  change g (e x : OnePoint X) - g OnePoint.infty = f x
  rw [hzero, sub_zero]
  exact congrFun hg (x : OnePoint Z)

end Bost.Analytic
