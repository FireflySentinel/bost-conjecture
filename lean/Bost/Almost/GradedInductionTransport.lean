module

public import Bost.Analytic.GradedHomotopyTransport
public import Bost.Almost.InducedSelfAdjointEvaluation
public import Bost.Almost.InducedHomotopy

@[expose] public noncomputable section

open Bost.Analytic Set Filter Topology TopologicalSpace MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped BoundedContinuousFunction unitInterval

namespace Bost.Analytic.GradingTransport

variable {G A B D : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {δ : IsometricAction ℂ G D}
  {κA : CoefficientGrading α} {κB : CoefficientGrading β} {κD : CoefficientGrading δ}
  {c : ContinuousKasparovCycle α β} (j : GradingTransport c κA κB)

theorem star_operator (x : c.E.hilbert.V) : j.J ((star c.operator).val x) = (star c.operator).val (j.J x) := by
  apply c.E.hilbert.eq_of_inner_eq
  intro y
  calc
    _ = κB.grade (c.E.hilbert.inner (j.J y) ((star c.operator).val x)) := by
      rw [← j.inner,j.square]
    _ = κB.grade (c.E.hilbert.inner (c.operator.val (j.J y)) x) := by
      rw [← c.E.hilbert.isAdjoint_star c.operator]
    _ = κB.grade (c.E.hilbert.inner (j.J (c.operator.val y)) (j.J (j.J x))) := by
      rw [j.operator,j.square]
    _ = c.E.hilbert.inner (c.operator.val y) (j.J x) := by
      have h := congrArg κB.grade (j.inner (c.operator.val y) (j.J x))
      rw [κB.involutive] at h
      exact h
    _ = _ := c.E.hilbert.isAdjoint_star c.operator y (j.J x)

variable [IsTopologicalGroup G]

def localSelfAdjoint : GradingTransport c.localSelfAdjointCycle κA κB where
  J := j.J
  square := j.square
  right := j.right
  inner := j.inner
  equivariant := j.equivariant
  grading := j.grading
  representation := j.representation
  operator x := by
    change c.E.hilbert.V at x
    change j.J (c.toKasparovCycle.selfAdjointCycle.operator.val x) = c.toKasparovCycle.selfAdjointCycle.operator.val (j.J x)
    rw [c.toKasparovCycle.selfAdjointCycle_operator_eq]
    change j.J (((1/2:ℝ):ℂ) • (c.operator.val x+(star c.operator).val x)) =
      ((1/2:ℝ):ℂ) • (c.operator.val (j.J x)+(star c.operator).val (j.J x))
    rw [map_smul,map_add,j.operator,j.star_operator]

omit [IsTopologicalGroup G] in
def changeRightCoefficients (e : IsometricStarAlgebraEquiv ℂ B D)
    (he : ∀ g b, e.toLinearIsometryEquiv (β g b) = δ g (e.toLinearIsometryEquiv b))
    (hgrade : ∀ b, e.toLinearIsometryEquiv (κB.grade b) = κD.grade (e.toLinearIsometryEquiv b)) :
    GradingTransport (c.changeCoefficients e he) κA κD where
  J := j.J
  square := j.square
  right x d := by
    change c.E.hilbert.V at x
    change j.J (c.E.hilbert.right (e.toLinearIsometryEquiv.symm d) x) =
      c.E.hilbert.right (e.toLinearIsometryEquiv.symm (κD.grade d)) (j.J x)
    rw [j.right]
    congr 2
    apply e.toLinearIsometryEquiv.injective
    rw [hgrade,e.toLinearIsometryEquiv.apply_symm_apply,e.toLinearIsometryEquiv.apply_symm_apply]
  inner x y := by
    change c.E.hilbert.V at x y
    change e.toLinearIsometryEquiv (c.E.hilbert.inner (j.J x) (j.J y)) =
      κD.grade (e.toLinearIsometryEquiv (c.E.hilbert.inner x y))
    rw [j.inner,hgrade]
  equivariant := j.equivariant
  grading := j.grading
  operator := j.operator
  representation := j.representation

end Bost.Analytic.GradingTransport

namespace Bost.Lafforgue.Dirac

section GradeCoeff

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G) [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ K B} [β.PreservesStar]
  (κ : CoefficientGrading β)

def inducedGradeSection (f : Induced K β) : G →ᵇ B :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun g => κ.grade ((f : G →ᵇ B) g))
    ((AddMonoidHomClass.isometry_of_norm κ.grade κ.norm_grade).continuous.comp (f : G →ᵇ B).continuous) ‖f‖
    (fun g => (κ.norm_grade _).trans_le (f.norm_apply_le g))

def inducedGradeHom : Induced K β →⋆ₙₐ[ℂ] Induced K β where
  toFun f := ⟨inducedGradeSection K κ f,⟨fun g k => by
    change κ.grade ((f : G →ᵇ B) (g*k)) = β k⁻¹ (κ.grade ((f : G →ᵇ B) g))
    rw [f.apply_mul,κ.equivariant],f.vanishes.mono (fun g => (κ.norm_grade _).le)⟩⟩
  map_zero' := Subtype.ext (BoundedContinuousFunction.ext fun _ => map_zero κ.grade)
  map_add' f h := Subtype.ext (BoundedContinuousFunction.ext fun g => map_add κ.grade ((f:G →ᵇ B) g) ((h:G →ᵇ B) g))
  map_mul' f h := Subtype.ext (BoundedContinuousFunction.ext fun g => map_mul κ.grade ((f:G →ᵇ B) g) ((h:G →ᵇ B) g))
  map_smul' r f := Subtype.ext (BoundedContinuousFunction.ext fun g => map_smul κ.grade r ((f:G →ᵇ B) g))
  map_star' f := Subtype.ext (BoundedContinuousFunction.ext fun g => map_star κ.grade ((f:G →ᵇ B) g))

omit [IsTopologicalGroup G] in
@[simp] theorem inducedGradeHom_apply (f : Induced K β) (g : G) :
    (inducedGradeHom K κ f : G →ᵇ B) g = κ.grade ((f : G →ᵇ B) g) := rfl

def inducedCoefficientGrading : CoefficientGrading (inducedAction K β) where
  grade := inducedGradeHom K κ
  involutive f := Subtype.ext (BoundedContinuousFunction.ext fun g => κ.involutive ((f:G →ᵇ B) g))
  equivariant _ _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)

end GradeCoeff

section GradeModule

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G) [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ K B}
  (E : EquivariantHilbertModule β) (J : E.hilbert.V →ₗᵢ[ℂ] E.hilbert.V)
  (hJ : ∀ k x, J (E.act k x) = E.act k (J x))

local notation "U" => inducedSectionMap K E E J.toContinuousLinearMap hJ

def inducedGradeIsometry : InducedSections K E →ₗᵢ[ℂ] InducedSections K E where
  toLinearMap := (U).toLinearMap
  norm_map' x := by
    change ‖U x‖ = ‖x‖
    apply le_antisymm
    · exact (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr fun g =>
        (J.norm_map (x.val g)).trans_le (inducedSection_norm_apply_le K E x g)
    · exact (BoundedContinuousFunction.norm_le (norm_nonneg (U x))).mpr fun g =>
        (J.norm_map (x.val g)).symm.trans_le (inducedSection_norm_apply_le K E (U x) g)

omit [IsTopologicalGroup G] in
@[simp] theorem inducedGradeIsometry_apply (x : InducedSections K E) (g : G) :
    (inducedGradeIsometry K E J hJ x).val g = J (x.val g) := rfl

end GradeModule

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (K : Subgroup G)
  [MeasurableSpace K] [BorelSpace K]
  {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [SeparableSpace B]
  {α : IsometricAction ℂ K A} {β : IsometricAction ℂ K B} [α.PreservesStar] [β.PreservesStar]
  (c : ContinuousKasparovCycle α β)
  (κA : CoefficientGrading α) (κB : CoefficientGrading β) (j : GradingTransport c κA κB)
  (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G)) (P : InducedCutoffPartition K μ hK)
  (hSelf : star c.operator = c.operator)

local notation "JJ" => inducedGradeIsometry K c.E j.J j.equivariant
local notation "Q" => inducedCycle K c μ hK P hSelf
local instance gradedInductionStrongModule : c.E.StronglyContinuous := c.continuous_module

def inducedGradingTransport : GradingTransport (Q) (inducedCoefficientGrading K κA) (inducedCoefficientGrading K κB) where
  J := by
    change InducedSections K c.E →ₗᵢ[ℂ] InducedSections K c.E
    exact JJ
  square x := by
    change JJ (JJ x) = x
    exact Subtype.ext (BoundedContinuousFunction.ext fun g => j.square (x.val g))
  right x b := by
    change JJ ((inducedHilbertModule K c.E).right b x) =
      (inducedHilbertModule K c.E).right (inducedGradeHom K κB b) (JJ x)
    exact Subtype.ext (BoundedContinuousFunction.ext fun g => j.right (x.val g) ((b : G →ᵇ B) g))
  inner x y := by
    change (inducedHilbertModule K c.E).inner (JJ x) (JJ y) =
      inducedGradeHom K κB ((inducedHilbertModule K c.E).inner x y)
    exact Subtype.ext (BoundedContinuousFunction.ext fun g => j.inner (x.val g) (y.val g))
  equivariant g x := by
    change JJ (inducedSectionAction K c.E g x) = inducedSectionAction K c.E g (JJ x)
    exact Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
  grading x := by
    change JJ ((inducedGrading K c).val x) = (inducedGrading K c).val (JJ x)
    exact Subtype.ext (BoundedContinuousFunction.ext fun g => j.grading (x.val g))
  representation a x := by
    change JJ (inducedRepresentation K c a x) = inducedRepresentation K c (inducedGradeHom K κA a) (JJ x)
    exact Subtype.ext (BoundedContinuousFunction.ext fun g => j.representation ((a : G →ᵇ A) g) (x.val g))
  operator x := inducedAverageField_intertwine K c.E c.E μ hK P j.J.toContinuousLinearMap j.equivariant
    c.operator.val c.operator.val j.operator x

end Bost.Lafforgue.Dirac
