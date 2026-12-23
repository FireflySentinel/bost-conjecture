module

public import Bost.LocallyCompact.KasparovCycle

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic

variable {𝕜 B D : Type*} [RCLike 𝕜]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [StarRing D] [CStarRing D] [StarModule 𝕜 D]

structure IsometricStarAlgebraEquiv (𝕜 B D : Type*) [RCLike 𝕜]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B]
    [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [StarRing D] extends B ≃ₗᵢ[𝕜] D where
  map_mul (b c : B) : toLinearIsometryEquiv (b * c) = toLinearIsometryEquiv b * toLinearIsometryEquiv c
  map_star (b : B) : toLinearIsometryEquiv (star b) = star (toLinearIsometryEquiv b)

namespace IsometricStarAlgebraEquiv

variable (e : IsometricStarAlgebraEquiv 𝕜 B D)

omit [CStarRing B] [StarModule 𝕜 B] [CStarRing D] [StarModule 𝕜 D] in
@[simp] theorem symm_map_mul (d d' : D) :
    e.toLinearIsometryEquiv.symm (d * d') = e.toLinearIsometryEquiv.symm d * e.toLinearIsometryEquiv.symm d' := by
  apply e.toLinearIsometryEquiv.injective
  rw [e.map_mul]
  simp

end IsometricStarAlgebraEquiv

namespace HilbertModule

variable (M : HilbertModule 𝕜 B) (e : IsometricStarAlgebraEquiv 𝕜 B D)

abbrev changeCoefficients : HilbertModule 𝕜 D where
  V := M.V
  right := M.right.comp e.toLinearIsometryEquiv.symm.toLinearIsometry.toContinuousLinearMap
  right_mul d d' x := by
    change M.right (e.toLinearIsometryEquiv.symm (d * d')) x = M.right (e.toLinearIsometryEquiv.symm d') (M.right (e.toLinearIsometryEquiv.symm d) x)
    rw [e.symm_map_mul, M.right_mul]
  right_bound d x := by
    change ‖M.right (e.toLinearIsometryEquiv.symm d) x‖ ≤ _
    rw [← e.toLinearIsometryEquiv.symm.norm_map d]
    exact M.right_bound _ _
  inner x y := e.toLinearIsometryEquiv (M.inner x y)
  inner_add x y z := by rw [M.inner_add, map_add]
  inner_smul r x y := by rw [M.inner_smul, map_smul]
  inner_right x y d := by
    change e.toLinearIsometryEquiv (M.inner x (M.right (e.toLinearIsometryEquiv.symm d) y)) = _
    rw [M.inner_right, e.map_mul, e.toLinearIsometryEquiv.apply_symm_apply]
  inner_star x y := by rw [← e.map_star, M.inner_star]
  inner_positive x := by
    obtain ⟨b, hb⟩ := M.inner_positive x
    exact ⟨e.toLinearIsometryEquiv b, by rw [hb, e.map_mul, e.map_star]⟩
  inner_norm x := by rw [e.toLinearIsometryEquiv.norm_map, M.inner_norm]
  inner_bound x y := by rw [e.toLinearIsometryEquiv.norm_map]; exact M.inner_bound _ _

omit [StarModule 𝕜 B] [StarModule 𝕜 D] in
@[simp] theorem changeCoefficients_inner (x y : M.V) :
    (M.changeCoefficients e).inner x y = e.toLinearIsometryEquiv (M.inner x y) := rfl

omit [StarModule 𝕜 B] [StarModule 𝕜 D] in
@[simp] theorem changeCoefficients_right (d : D) (x : M.V) :
    (M.changeCoefficients e).right d x = M.right (e.toLinearIsometryEquiv.symm d) x := rfl

omit [StarModule 𝕜 B] [StarModule 𝕜 D] in
@[simp] theorem changeCoefficients_isAdjoint_iff (T S : M.V →L[𝕜] M.V) :
    (M.changeCoefficients e).IsAdjoint T S ↔ M.IsAdjoint T S := by
  constructor
  · intro h x y
    exact e.toLinearIsometryEquiv.injective (h x y)
  · intro h x y
    exact congrArg e.toLinearIsometryEquiv (h x y)

def changeCoefficientsAdjointable (T : M.adjointable) : (M.changeCoefficients e).adjointable :=
  ⟨T.val, (star T).val, (M.changeCoefficients_isAdjoint_iff e _ _).mpr (M.isAdjoint_star T)⟩

@[simp] theorem changeCoefficientsAdjointable_star_val (T : M.adjointable) :
    (star (M.changeCoefficientsAdjointable e T)).val = (star T).val := by
  exact ((M.changeCoefficients e).isAdjoint_star _).unique
    ((M.changeCoefficients_isAdjoint_iff e _ _).mpr (M.isAdjoint_star T))

omit [StarModule 𝕜 B] [StarModule 𝕜 D] in
@[simp] theorem changeCoefficients_rankOne (x y : M.V) :
    (M.changeCoefficients e).rankOne x y = M.rankOne x y := by
  ext z
  simp

omit [StarModule 𝕜 B] [StarModule 𝕜 D] in
@[simp] theorem changeCoefficients_compactOperators : (M.changeCoefficients e).compactOperators = M.compactOperators := by
  unfold compactOperators
  simp only [changeCoefficients_rankOne]

omit [StarModule 𝕜 B] [StarModule 𝕜 D] in
theorem CountablyGenerated.changeCoefficients {M : HilbertModule 𝕜 B} (hM : M.CountablyGenerated) :
    (M.changeCoefficients e).CountablyGenerated := by
  obtain ⟨v, hv⟩ := hM
  use v
  have hgen : ({z : M.V | ∃ n d, (M.changeCoefficients e).right d (v n) = z}) =
      {z : M.V | ∃ n b, M.right b (v n) = z} := by
    ext z
    constructor
    · rintro ⟨n, d, hd⟩
      exact ⟨n, e.toLinearIsometryEquiv.symm d, hd⟩
    · rintro ⟨n, b, hb⟩
      refine ⟨n, e.toLinearIsometryEquiv b, ?_⟩
      change M.right (e.toLinearIsometryEquiv.symm (e.toLinearIsometryEquiv b)) (v n) = z
      simpa only [e.toLinearIsometryEquiv.symm_apply_apply] using hb
  rw [hgen]
  exact hv

end HilbertModule

variable {G : Type*} [Group G] {β : IsometricAction 𝕜 G B} {δ : IsometricAction 𝕜 G D}
    (e : IsometricStarAlgebraEquiv 𝕜 B D)
    (he : ∀ g b, e.toLinearIsometryEquiv (β g b) = δ g (e.toLinearIsometryEquiv b))

namespace EquivariantHilbertModule

abbrev changeCoefficients (E : EquivariantHilbertModule β) : EquivariantHilbertModule δ where
  hilbert := E.hilbert.changeCoefficients e
  act := E.act
  act_one := E.act_one
  act_mul := E.act_mul
  act_right g x d := by
    rw [E.hilbert.changeCoefficients_right, E.hilbert.changeCoefficients_right, E.act_right]
    have hd : β g (e.toLinearIsometryEquiv.symm d) = e.toLinearIsometryEquiv.symm (δ g d) := by
      apply e.toLinearIsometryEquiv.injective
      simp only [he, e.toLinearIsometryEquiv.apply_symm_apply]
    rw [hd]
  act_inner g x y := by rw [E.hilbert.changeCoefficients_inner, E.hilbert.changeCoefficients_inner, E.act_inner, he]

end EquivariantHilbertModule

namespace KasparovCycle

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    {α : IsometricAction 𝕜 G A}

def changeCoefficients (c : KasparovCycle α β) : KasparovCycle α δ where
  E := c.E.changeCoefficients e he
  countablyGenerated := c.countablyGenerated.changeCoefficients e
  grading := c.E.hilbert.changeCoefficientsAdjointable e c.grading
  grading_star := by
    apply Subtype.ext
    rw [HilbertModule.changeCoefficientsAdjointable_star_val]
    exact congrArg Subtype.val c.grading_star
  grading_square := Subtype.ext (congrArg (fun T : c.E.hilbert.adjointable => T.val) c.grading_square)
  grading_equivariant g := Subtype.ext (congrArg (fun T : c.E.hilbert.adjointable => T.val) (c.grading_equivariant g))
  representation := c.representation
  representation_star a := (c.E.hilbert.changeCoefficients_isAdjoint_iff e _ _).mpr (c.representation_star a)
  representation_bound := c.representation_bound
  representation_even := c.representation_even
  representation_equivariant := c.representation_equivariant
  operator := c.E.hilbert.changeCoefficientsAdjointable e c.operator
  operator_odd := Subtype.ext (congrArg (fun T : c.E.hilbert.adjointable => T.val) c.operator_odd)
  compact_commutator a := by
    change _ ∈ (c.E.hilbert.changeCoefficients e).compactOperators
    rw [HilbertModule.changeCoefficients_compactOperators]
    exact c.compact_commutator a
  compact_square a := by
    change _ ∈ (c.E.hilbert.changeCoefficients e).compactOperators
    rw [HilbertModule.changeCoefficients_compactOperators]
    exact c.compact_square a
  compact_adjoint a := by
    change _ ∈ (c.E.hilbert.changeCoefficients e).compactOperators
    rw [HilbertModule.changeCoefficients_compactOperators,
      HilbertModule.changeCoefficientsAdjointable_star_val]
    exact c.compact_adjoint a
  compact_equivariance g a := by
    change _ ∈ (c.E.hilbert.changeCoefficients e).compactOperators
    rw [HilbertModule.changeCoefficients_compactOperators]
    exact c.compact_equivariance g a

end KasparovCycle

namespace ContinuousKasparovCycle

variable [TopologicalSpace G] {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    {α : IsometricAction 𝕜 G A}

def changeCoefficients (c : ContinuousKasparovCycle α β) : ContinuousKasparovCycle α δ where
  toKasparovCycle := KasparovCycle.changeCoefficients e he c.toKasparovCycle
  continuous_domain := c.continuous_domain
  continuous_codomain := ⟨fun d => (e.toLinearIsometryEquiv.continuous.comp
    (c.continuous_codomain.continuous_orbit (e.toLinearIsometryEquiv.symm d))).congr (fun g => by
      rw [Function.comp_apply, he, e.toLinearIsometryEquiv.apply_symm_apply])⟩
  continuous_module := ⟨fun v => c.continuous_module.continuous_orbit v⟩
  continuous_equivariance_defect := c.continuous_equivariance_defect

end ContinuousKasparovCycle
end Bost.Analytic
