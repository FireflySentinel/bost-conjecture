module

public import Bost.Analytic.GradedHomomorphismIdentity
public import Bost.KK.External.HomotopyTransport

@[expose] public noncomputable section

open ContinuousLinearMap Bost.KK.External
open scoped unitInterval

namespace Bost.Analytic

namespace IsometricStarAlgebraEquiv

variable {B D : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D]
  (e : IsometricStarAlgebraEquiv ℂ B D)

def inverseHom : D →⋆ₙₐ[ℂ] B where
  toFun := e.toLinearIsometryEquiv.symm
  map_zero' := map_zero e.toLinearIsometryEquiv.symm
  map_add' := map_add e.toLinearIsometryEquiv.symm
  map_smul' := map_smul e.toLinearIsometryEquiv.symm
  map_mul' := e.symm_map_mul
  map_star' d := by
    apply e.toLinearIsometryEquiv.injective
    rw [e.toLinearIsometryEquiv.apply_symm_apply,e.map_star,e.toLinearIsometryEquiv.apply_symm_apply]

@[simp] theorem inverseHom_apply (d : D) : e.inverseHom d = e.toLinearIsometryEquiv.symm d := rfl

variable {G : Type*} [Group G] [TopologicalSpace G] {β : IsometricAction ℂ G B} {δ : IsometricAction ℂ G D}
  (κB : CoefficientGrading β) (κD : CoefficientGrading δ)
  (he : ∀ g b, e.toLinearIsometryEquiv (β g b) = δ g (e.toLinearIsometryEquiv b))
  (hg : ∀ b, e.toLinearIsometryEquiv (κB.grade b) = κD.grade (e.toLinearIsometryEquiv b))

omit [TopologicalSpace G] in
include he in
theorem inverseHom_equivariant (g : G) (d : D) : e.inverseHom (δ g d) = β g (e.inverseHom d) := by
  apply e.toLinearIsometryEquiv.injective
  rw [inverseHom_apply,inverseHom_apply,he,e.toLinearIsometryEquiv.apply_symm_apply,e.toLinearIsometryEquiv.apply_symm_apply]

omit [TopologicalSpace G] in
include hg in
theorem inverseHom_grade (d : D) : e.inverseHom (κD.grade d) = κB.grade (e.inverseHom d) := by
  apply e.toLinearIsometryEquiv.injective
  rw [inverseHom_apply,inverseHom_apply,hg,e.toLinearIsometryEquiv.apply_symm_apply,e.toLinearIsometryEquiv.apply_symm_apply]

omit [TopologicalSpace G] in
include hg in
theorem pathIso_grade (b : C(I,B)) :
    (pathIso e).toLinearIsometryEquiv ((κB.sectionGrading (J := I)).grade b) =
      (κD.sectionGrading (J := I)).grade ((pathIso e).toLinearIsometryEquiv b) :=
  ContinuousMap.ext fun t => hg (b t)

end IsometricStarAlgebraEquiv

namespace GradedKasparovCycle

variable {G A B C D : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  {γ : IsometricAction ℂ G C} {δ : IsometricAction ℂ G D}
  {κA : CoefficientGrading α} {κB : CoefficientGrading β}
  {κC : CoefficientGrading γ} {κD : CoefficientGrading δ}
  (eA : IsometricStarAlgebraEquiv ℂ A C) (eB : IsometricStarAlgebraEquiv ℂ B D)
  (heA : ∀ g a, eA.toLinearIsometryEquiv (α g a) = γ g (eA.toLinearIsometryEquiv a))
  (heB : ∀ g b, eB.toLinearIsometryEquiv (β g b) = δ g (eB.toLinearIsometryEquiv b))
  (hgA : ∀ a, eA.toLinearIsometryEquiv (κA.grade a) = κC.grade (eA.toLinearIsometryEquiv a))
  (hgB : ∀ b, eB.toLinearIsometryEquiv (κB.grade b) = κD.grade (eB.toLinearIsometryEquiv b))
  (c : GradedKasparovCycle κA κB)

def coefficientTransport : GradedKasparovCycle κC κD where
  E := c.E.changeCoefficients eB heB
  countablyGenerated := c.countablyGenerated.changeCoefficients eB
  grading := c.grading
  grading_square := c.grading_square
  grading_right x b := by
    change c.grading (c.E.hilbert.right (eB.inverseHom b) x) =
      c.E.hilbert.right (eB.inverseHom (κD.grade b)) (c.grading x)
    rw [c.grading_right,eB.inverseHom_grade κB κD hgB]
  grading_inner x y := by
    change eB.toLinearIsometryEquiv (c.E.hilbert.inner (c.grading x) (c.grading y)) =
      κD.grade (eB.toLinearIsometryEquiv (c.E.hilbert.inner x y))
    rw [c.grading_inner,hgB]
  grading_equivariant := c.grading_equivariant
  representation := c.representation.comp eA.inverseHom.toNonUnitalAlgHom
  representation_star a := by
    apply (c.E.hilbert.changeCoefficients_isAdjoint_iff eB _ _).mpr
    change c.E.hilbert.IsAdjoint (c.representation (eA.inverseHom a)) (c.representation (eA.inverseHom (star a)))
    rw [map_star]
    exact c.representation_star _
  representation_bound a := (c.representation_bound (eA.inverseHom a)).trans_eq (eA.toLinearIsometryEquiv.symm.norm_map a)
  representation_grade a x := by
    change c.grading (c.representation (eA.inverseHom a) x) =
      c.representation (eA.inverseHom (κC.grade a)) (c.grading x)
    rw [c.representation_grade,eA.inverseHom_grade κA κC hgA]
  representation_equivariant g a := by
    change c.E.translateMap g (c.representation (eA.inverseHom a)) = c.representation (eA.inverseHom (γ g a))
    rw [c.representation_equivariant,eA.inverseHom_equivariant heA]
  operator := c.E.hilbert.changeCoefficientsAdjointable eB c.operator
  operator_odd := c.operator_odd
  compact_commutator a := by
    change (c.operator.val * c.representation (eA.inverseHom a) -
      c.representation (eA.inverseHom (κC.grade a)) * c.operator.val) ∈ (c.E.hilbert.changeCoefficients eB).compactOperators
    rw [HilbertModule.changeCoefficients_compactOperators,eA.inverseHom_grade κA κC hgA]
    exact c.compact_commutator _
  compact_square a := by
    change _ ∈ (c.E.hilbert.changeCoefficients eB).compactOperators
    rw [HilbertModule.changeCoefficients_compactOperators]
    exact c.compact_square (eA.inverseHom a)
  compact_adjoint a := by
    change _ ∈ (c.E.hilbert.changeCoefficients eB).compactOperators
    rw [HilbertModule.changeCoefficients_compactOperators,HilbertModule.changeCoefficientsAdjointable_star_val]
    exact c.compact_adjoint (eA.inverseHom a)
  compact_equivariance g a := by
    change _ ∈ (c.E.hilbert.changeCoefficients eB).compactOperators
    rw [HilbertModule.changeCoefficients_compactOperators]
    exact c.compact_equivariance g (eA.inverseHom a)
  continuous_domain := ⟨fun a => (eA.toLinearIsometryEquiv.continuous.comp
    (c.continuous_domain.continuous_orbit (eA.inverseHom a))).congr fun g => by
      change eA.toLinearIsometryEquiv (α g (eA.toLinearIsometryEquiv.symm a)) = γ g a
      rw [heA,eA.toLinearIsometryEquiv.apply_symm_apply]⟩
  continuous_codomain := ⟨fun b => (eB.toLinearIsometryEquiv.continuous.comp
    (c.continuous_codomain.continuous_orbit (eB.inverseHom b))).congr fun g => by
      change eB.toLinearIsometryEquiv (β g (eB.toLinearIsometryEquiv.symm b)) = δ g b
      rw [heB,eB.toLinearIsometryEquiv.apply_symm_apply]⟩
  continuous_module := ⟨fun v => c.continuous_module.continuous_orbit v⟩
  continuous_equivariance_defect a := c.continuous_equivariance_defect (eA.inverseHom a)

local notation "T" => coefficientTransport eA eB heA heB hgA hgB c

theorem coefficientTransport_degenerate (h : c.Degenerate) : (T).Degenerate := by
  refine ⟨?_,fun a => h.2.1 (eA.inverseHom a),?_,fun g a => h.2.2.2 g (eA.inverseHom a)⟩
  · intro a
    change c.operator.val * c.representation (eA.inverseHom a) =
      c.representation (eA.inverseHom (κC.grade a)) * c.operator.val
    rw [eA.inverseHom_grade κA κC hgA]
    exact h.1 _
  · intro a
    change (c.operator.val - (star (c.E.hilbert.changeCoefficientsAdjointable eB c.operator)).val) *
      c.representation (eA.inverseHom a) = 0
    rw [HilbertModule.changeCoefficientsAdjointable_star_val]
    exact h.2.2.1 _

end GradedKasparovCycle

section Path

variable {G A B C D : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  {γ : IsometricAction ℂ G C} {δ : IsometricAction ℂ G D}
  {κA : CoefficientGrading α} {κB : CoefficientGrading β}
  {κC : CoefficientGrading γ} {κD : CoefficientGrading δ}
  (eA : IsometricStarAlgebraEquiv ℂ A C) (eB : IsometricStarAlgebraEquiv ℂ B D)
  (heA : ∀ g a, eA.toLinearIsometryEquiv (α g a) = γ g (eA.toLinearIsometryEquiv a))
  (heB : ∀ g b, eB.toLinearIsometryEquiv (β g b) = δ g (eB.toLinearIsometryEquiv b))
  (hgA : ∀ a, eA.toLinearIsometryEquiv (κA.grade a) = κC.grade (eA.toLinearIsometryEquiv a))
  (hgB : ∀ b, eB.toLinearIsometryEquiv (κB.grade b) = κD.grade (eB.toLinearIsometryEquiv b))

local notation "T" => GradedKasparovCycle.coefficientTransport eA eB heA heB hgA hgB
local notation "TP" => GradedKasparovCycle.coefficientTransport eA (pathIso eB) heA
  (pathIso_equivariant eB heB) hgA (eB.pathIso_grade κB κD hgB)

def GradedFiberEvaluation.coefficientTransport
    {p : GradedKasparovCycle κA (κB.sectionGrading (J := I))} {c : GradedKasparovCycle κA κB}
    {t : I} (ev : GradedFiberEvaluation p t c) : GradedFiberEvaluation (TP p) t (T c) where
  map := ev.map
  dense := ev.dense
  right x b := ev.right x ((pathIso eB).inverseHom b)
  inner x y := congrArg eB.toLinearIsometryEquiv (ev.inner x y)
  action := ev.action
  grading := ev.grading
  representation a x := ev.representation (eA.inverseHom a) x
  operator := ev.operator

def GradedKasparovHomotopy.coefficientTransport
    {c d : GradedKasparovCycle κA κB} (h : GradedKasparovHomotopy c d) :
    GradedKasparovHomotopy (T c) (T d) where
  pathCycle := TP h.pathCycle
  start := h.start.coefficientTransport eA eB heA heB hgA hgB
  finish := h.finish.coefficientTransport eA eB heA heB hgA hgB

theorem GradedClassRel.coefficientTransport {c d : GradedKasparovCycle κA κB}
    (h : GradedClassRel c d) : GradedClassRel (T c) (T d) := by
  induction h with
  | rel c d h => exact Relation.EqvGen.rel _ _ ⟨h.some.coefficientTransport eA eB heA heB hgA hgB⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Path

section Identity

variable {G B D : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D]
  {β : IsometricAction ℂ G B} {δ : IsometricAction ℂ G D}
  {κB : CoefficientGrading β} {κD : CoefficientGrading δ}
  (e : IsometricStarAlgebraEquiv ℂ B D)
  (he : ∀ g b, e.toLinearIsometryEquiv (β g b) = δ g (e.toLinearIsometryEquiv b))
  (hg : ∀ b, e.toLinearIsometryEquiv (κB.grade b) = κD.grade (e.toLinearIsometryEquiv b))
  (c : GradedKasparovCycle κB κB) (h : GradedHomomorphismIdentity κB c)

def GradedHomomorphismIdentity.coefficientTransport :
    GradedHomomorphismIdentity κD (c.coefficientTransport e e he he hg hg) where
  map := h.map.trans e.toLinearIsometryEquiv
  inner x y := by
    change c.E.hilbert.V at x y
    change star (e.toLinearIsometryEquiv (h.map x)) * e.toLinearIsometryEquiv (h.map y) =
      e.toLinearIsometryEquiv (c.E.hilbert.inner x y)
    rw [← e.map_star,← e.map_mul,h.inner]
  right x b := by
    change c.E.hilbert.V at x
    change e.toLinearIsometryEquiv (h.map (c.E.hilbert.right (e.toLinearIsometryEquiv.symm b) x)) =
      e.toLinearIsometryEquiv (h.map x) * b
    rw [h.right,e.map_mul,e.toLinearIsometryEquiv.apply_symm_apply]
  equivariant g x := by
    change c.E.hilbert.V at x
    change e.toLinearIsometryEquiv (h.map (c.E.act g x)) = δ g (e.toLinearIsometryEquiv (h.map x))
    rw [h.equivariant,he]
  grading x := by
    change c.E.hilbert.V at x
    change e.toLinearIsometryEquiv (h.map (c.grading x)) = κD.grade (e.toLinearIsometryEquiv (h.map x))
    rw [h.grading,hg]
  representation b x := by
    change c.E.hilbert.V at x
    change e.toLinearIsometryEquiv (h.map (c.representation (e.toLinearIsometryEquiv.symm b) x)) =
      b * e.toLinearIsometryEquiv (h.map x)
    rw [h.representation,e.map_mul,e.toLinearIsometryEquiv.apply_symm_apply]
  operator := h.operator

end Identity

end Bost.Analytic
