module

public import Bost.Amenable.HigsonKasparovDeformationNorm
public import OAI.Analysis.WeakInfiniteness.NonUnitalClosedRange

@[expose] public noncomputable section

open Filter Topology Set Metric ContinuousLinearMap MeasureTheory OAI.WeakPureInfiniteness
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem exists_pointCutoff (x : E) (U : Set E) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ f : C₀(E,ℂ), f x=1 ∧ ∀ y ∉ U, f y=0 := by
  have hsub : {x} ⊆ U := Set.singleton_subset_iff.mpr hx
  obtain ⟨f,hf,hc,hs,_⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hU hsub
  let g : C₀(E,ℂ) := ⟨⟨fun t => (f t : ℂ),Complex.continuous_ofReal.comp f.continuous⟩,
    ((show HasCompactSupport f from hc).comp_left Complex.ofReal_zero).is_zero_at_infty⟩
  refine ⟨g,?_ ,?_⟩
  · change (f x : ℂ)=1
    rw [show f x=1 from hf (Set.mem_singleton x),Complex.ofReal_one]
  · intro y hy
    change (f y : ℂ)=0
    have h : f y=0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hy (hs h)
    rw [h,Complex.ofReal_zero]

theorem evaluationZero_elementary_mem_range (f g : C₀(E,ℂ)) :
    c0Product f g ∈ (evaluationZero (E:=E)).range :=
  ⟨⟨elementarySection f g,elementary_in_deformation f g⟩,rfl⟩

theorem evaluationZero_denseRange :
    DenseRange (evaluationZero (E:=E)) := by
  let S := (evaluationZero (E:=E)).range
  have hsep : ∀ ⦃x y : E × E⦄, x ≠ y → ∃ f ∈ S, (f : C₀(E × E,ℂ)) x ≠ f y := by
    intro x y hxy
    by_cases h₁ : x.1=y.1
    · have h₂ : x.2 ≠ y.2 := fun he => hxy (Prod.ext h₁ he)
      obtain ⟨f,hf,_⟩ := exists_pointCutoff x.1 univ isOpen_univ (mem_univ _)
      obtain ⟨g,hg,hgz⟩ := exists_pointCutoff x.2 {y.2}ᶜ isClosed_singleton.isOpen_compl
        (by exact h₂)
      refine ⟨c0Product f g,evaluationZero_elementary_mem_range f g,?_⟩
      rw [c0Product_apply,c0Product_apply,hf,hg,hgz y.2 (by simp),one_mul,mul_zero]
      exact one_ne_zero
    · obtain ⟨f,hf,hfz⟩ := exists_pointCutoff x.1 {y.1}ᶜ isClosed_singleton.isOpen_compl
        (by exact h₁)
      obtain ⟨g,hg,_⟩ := exists_pointCutoff x.2 univ isOpen_univ (mem_univ _)
      refine ⟨c0Product f g,evaluationZero_elementary_mem_range f g,?_⟩
      rw [c0Product_apply,c0Product_apply,hf,hg,hfz y.1 (by simp),one_mul,zero_mul]
      exact one_ne_zero
  have hnz : ∀ x : E × E, ∃ f ∈ S, (f : C₀(E × E,ℂ)) x ≠ 0 := by
    intro x
    obtain ⟨f,hf,_⟩ := exists_pointCutoff x.1 univ isOpen_univ (mem_univ _)
    obtain ⟨g,hg,_⟩ := exists_pointCutoff x.2 univ isOpen_univ (mem_univ _)
    refine ⟨c0Product f g,evaluationZero_elementary_mem_range f g,?_⟩
    rw [c0Product_apply,hf,hg,one_mul]
    exact one_ne_zero
  exact dense_nonunitalStarSubalgebra S hsep hnz

theorem evaluationZero_surjective : Function.Surjective (evaluationZero (E:=E)) := by
  intro x
  exact (nonUnitalStarHom_isClosed_range (evaluationZero (E:=E))).closure_subset
    (evaluationZero_denseRange x)

def compactOperators (E : Type*) [MeasureSpace E] :
    NonUnitalStarSubalgebra ℂ (Operators E) where
  carrier := {T | IsCompactOperator T}
  zero_mem' := isCompactOperator_zero
  add_mem' := fun hx hy => hx.add hy
  mul_mem' := fun hx _ => hx.comp_clm _
  smul_mem' := fun c _ hx => hx.smul c
  star_mem' := compact_star

theorem compactOperators_closed (E : Type*) [MeasureSpace E] :
    IsClosed (↑(compactOperators E) : Set (Operators E)) :=
  isClosed_setOfPred_isCompactOperator (σ₁₂:=RingHom.id ℂ) (M₁:=L2 E) (M₂:=L2 E)

instance compactOpsCStar (E : Type*) [MeasureSpace E] : NonUnitalCStarAlgebra (compactOperators E) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (compactOperators E) (h_closed := compactOperators_closed E)

def evaluationCompact (a : Time) : DeformationAlgebra E →⋆ₙₐ[ℂ] compactOperators E where
  toFun x := ⟨evaluationTime a x,deformation_compact x.property a⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  map_star' _ := Subtype.ext rfl

def scaledCompactField (t : Time) (T : Operators E) : Time →ᵇ Operators E :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun a => ((a : ℝ)/(t : ℝ)) • T,
      (continuous_subtype_val.div_const _).smul continuous_const⟩
    (2*(‖T‖/(t : ℝ))) fun a b => by
      have hb (r : Time) : ‖((r : ℝ)/(t : ℝ)) • T‖ ≤ ‖T‖/(t : ℝ) := by
        rw [norm_smul,Real.norm_of_nonneg (div_nonneg r.property.1.le t.property.1.le)]
        apply (mul_le_mul_of_nonneg_right
          ((div_le_div_iff_of_pos_right t.property.1).mpr r.property.2) (norm_nonneg _)).trans_eq
        ring
      rw [dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb a) (hb b))

theorem scaledCompactField_vanishes (t : Time) (T : Operators E) :
    Tendsto (fun a => scaledCompactField t T a) zeroFilter (𝓝 0) := by
  change Tendsto (fun a : Time => ((a : ℝ)/(t : ℝ)) • T) zeroFilter (𝓝 0)
  have h := (time_tendsto_zero.div_const (t:ℝ)).smul_const T
  have hz : (0:ℝ) • T=0 := by
    apply ContinuousLinearMap.ext
    intro u
    change (0:ℝ) • T u=0
    exact zero_smul ℝ (T u)
  rw [zero_div,hz] at h
  exact h

theorem evaluationCompact_surjective (t : Time) :
    Function.Surjective (evaluationCompact (E:=E) t) := by
  intro T
  let x : Section E := (0,scaledCompactField t T.val)
  have hx : x ∈ deformationAlgebra := by
    apply vanishing_in_deformation
    · exact ⟨rfl,scaledCompactField_vanishes t T.val⟩
    · intro a
      exact T.property.smul ((a:ℝ)/(t:ℝ))
  refine ⟨⟨x,hx⟩,?_⟩
  apply Subtype.ext
  change ((t:ℝ)/(t:ℝ)) • T.val=T.val
  rw [div_self (time_ne_zero t),one_smul]

end Bost.Amenable.HigsonKasparov.Deformation
