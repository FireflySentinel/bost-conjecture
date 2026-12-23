module

public import Bost.LocallyCompact.KasparovRestriction

@[expose] public section

noncomputable section
open Set Topology

namespace Bost.Analytic.KasparovCycle

variable {𝕜 : Type} {G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)
  (D : NonUnitalStarSubalgebra 𝕜 B)

local instance : CStarRing D where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

def restrictedRankClosure (V : Submodule 𝕜 c.E.hilbert.V) :
    Submodule 𝕜 (c.E.hilbert.V →L[𝕜] c.E.hilbert.V) :=
  (Submodule.span 𝕜 (range fun p : V × V => c.E.hilbert.rankOne p.1.val p.2.val)).topologicalClosure

structure RestrictionData where
  V : Submodule 𝕜 c.E.hilbert.V
  closed : IsClosed (V : Set c.E.hilbert.V)
  right : ∀ (d : D) (v : V), c.E.hilbert.right d.val v.val ∈ V
  inner : ∀ (v w : V), c.E.hilbert.inner v.val w.val ∈ D
  positive : ∀ v : V, ∃ d : D, c.E.hilbert.inner v.val v.val = star d.val * d.val
  act : ∀ g, MapsTo (c.E.act g) (V : Set c.E.hilbert.V) (V : Set c.E.hilbert.V)
  rep : ∀ a, MapsTo (c.representation a) (V : Set c.E.hilbert.V) (V : Set c.E.hilbert.V)
  grade : MapsTo c.grading.val (V : Set c.E.hilbert.V) (V : Set c.E.hilbert.V)
  op : MapsTo c.operator.val (V : Set c.E.hilbert.V) (V : Set c.E.hilbert.V)
  opAdjoint : MapsTo (star c.operator).val (V : Set c.E.hilbert.V) (V : Set c.E.hilbert.V)
  commutator : ∀ a, (c.operator.val * c.representation a - c.representation a * c.operator.val) ∈
    c.restrictedRankClosure V
  square : ∀ a, ((c.operator.val * c.operator.val - 1) * c.representation a) ∈
    c.restrictedRankClosure V
  adjoint : ∀ a, ((c.operator.val - (star c.operator).val) * c.representation a) ∈
    c.restrictedRankClosure V
  equivariance : ∀ g a, ((c.E.translateMap g c.operator.val - c.operator.val) * c.representation a) ∈
    c.restrictedRankClosure V

variable {c D} (d : c.RestrictionData D)

namespace RestrictionData

variable (δ : IsometricAction 𝕜 G D) (hδ : ∀ g b, (δ g b).val = β g b.val)

def hilbert : HilbertModule 𝕜 D :=
  c.E.hilbert.restrictCoefficients D d.V d.right d.inner d.closed d.positive

def equivariantHilbert : EquivariantHilbertModule δ :=
  c.E.restrictCoefficients D d.V δ hδ d.closed d.right d.inner d.positive d.act

variable [StarModule 𝕜 D]

def onAdjointable (T : c.E.hilbert.adjointable)
    (hT : MapsTo T.val (d.V : Set c.E.hilbert.V) (d.V : Set c.E.hilbert.V))
    (hT' : MapsTo (star T).val (d.V : Set c.E.hilbert.V) (d.V : Set c.E.hilbert.V)) :
    d.hilbert.adjointable :=
  c.E.hilbert.restrictAdjointable D d.V d.right d.inner d.closed d.positive T hT hT'

omit [TopologicalSpace G] [CStarRing A] [StarModule 𝕜 ↥D] in
theorem gradeAdjoint : MapsTo (star c.grading).val (d.V : Set c.E.hilbert.V) (d.V : Set c.E.hilbert.V) := by
  rw [c.grading_star]
  exact d.grade

def restrictedGrading : d.hilbert.adjointable :=
  d.onAdjointable c.grading d.grade d.gradeAdjoint

def restrictedOperator : d.hilbert.adjointable :=
  d.onAdjointable c.operator d.op d.opAdjoint

def stageRepresentation : A →ₙₐ[𝕜] (d.hilbert.V →L[𝕜] d.hilbert.V) :=
  c.restrictedRepresentation d.V d.rep

def stageTranslate (g : G) (T : d.hilbert.V →L[𝕜] d.hilbert.V) :
    d.hilbert.V →L[𝕜] d.hilbert.V := (d.equivariantHilbert δ hδ).translateMap g T

omit [TopologicalSpace G] [CStarRing A] in
theorem restrictedGrading_star : star d.restrictedGrading = d.restrictedGrading := by
  apply Subtype.ext
  change (star (c.E.hilbert.restrictAdjointable D d.V d.right d.inner d.closed d.positive
    c.grading d.grade d.gradeAdjoint)).val = _
  rw [c.E.hilbert.restrictAdjointable_star_val]
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (star c.grading).val x.val = c.grading.val x.val
  rw [c.grading_star]

omit [TopologicalSpace G] [CStarRing A] in
theorem restrictedGrading_square : d.restrictedGrading * d.restrictedGrading = 1 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun T : c.E.hilbert.adjointable => T.val x.val) c.grading_square

omit [TopologicalSpace G] [CStarRing A] in
theorem restrictedOperator_odd : d.restrictedGrading * d.restrictedOperator =
    -(d.restrictedOperator * d.restrictedGrading) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun T : c.E.hilbert.adjointable => T.val x.val) c.operator_odd

omit [TopologicalSpace G] [CStarRing A] in
theorem restrictedGrading_equivariant (g : G) :
    (d.equivariantHilbert δ hδ).translate g d.restrictedGrading = d.restrictedGrading := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun T : c.E.hilbert.adjointable => T.val x.val) (c.grading_equivariant g)

omit [TopologicalSpace G] [CStarRing A] in
theorem restrictedRepresentation_even (a : A) :
    d.restrictedGrading.val * d.stageRepresentation a = d.stageRepresentation a * d.restrictedGrading.val := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun T : c.E.hilbert.V →L[𝕜] c.E.hilbert.V => T x.val) (c.representation_even a)

omit [TopologicalSpace G] [CStarRing A] [StarModule 𝕜 ↥D] in
theorem restrictedRepresentation_equivariant (g : G) (a : A) :
    d.stageTranslate δ hδ g (d.stageRepresentation a) = d.stageRepresentation (α g a) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun T : c.E.hilbert.V →L[𝕜] c.E.hilbert.V => T x.val)
    (c.representation_equivariant g a)

omit [TopologicalSpace G] [CStarRing A] in
theorem restrictedCompact_commutator (a : A) :
    (d.restrictedOperator.val * d.stageRepresentation a -
      d.stageRepresentation a * d.restrictedOperator.val) ∈ d.hilbert.compactOperators := by
  let T := c.operator.val * c.representation a - c.representation a * c.operator.val
  have hT : MapsTo T (d.V : Set c.E.hilbert.V) (d.V : Set c.E.hilbert.V) :=
    fun _ hx => d.V.sub_mem (d.op (d.rep a hx)) (d.rep a (d.op hx))
  have h := c.E.hilbert.restrictOperator_mem_compact D d.V d.right d.inner d.closed d.positive hT
    (d.commutator a)
  exact h

omit [TopologicalSpace G] [CStarRing A] in
theorem restrictedCompact_square (a : A) :
    ((d.restrictedOperator.val * d.restrictedOperator.val - 1) *
      d.stageRepresentation a) ∈ d.hilbert.compactOperators := by
  let T := (c.operator.val * c.operator.val - 1) * c.representation a
  have hT : MapsTo T (d.V : Set c.E.hilbert.V) (d.V : Set c.E.hilbert.V) :=
    fun _ hx => d.V.sub_mem (d.op (d.op (d.rep a hx))) (d.rep a hx)
  exact c.E.hilbert.restrictOperator_mem_compact D d.V d.right d.inner d.closed d.positive hT
    (d.square a)

omit [TopologicalSpace G] [CStarRing A] in
theorem restrictedCompact_adjoint (a : A) :
    ((d.restrictedOperator.val - (star d.restrictedOperator).val) *
      d.stageRepresentation a) ∈ d.hilbert.compactOperators := by
  have hadj := c.E.hilbert.restrictAdjointable_star_val D d.V d.right d.inner
    d.closed d.positive c.operator d.op d.opAdjoint
  have he : (star d.restrictedOperator).val = (show d.hilbert.V →L[𝕜] d.hilbert.V from
    c.E.hilbert.restrictOperator d.V (star c.operator).val d.opAdjoint) := hadj
  rw [he]
  let T := (c.operator.val - (star c.operator).val) * c.representation a
  have hT : MapsTo T (d.V : Set c.E.hilbert.V) (d.V : Set c.E.hilbert.V) :=
    fun _ hx => d.V.sub_mem (d.op (d.rep a hx)) (d.opAdjoint (d.rep a hx))
  exact c.E.hilbert.restrictOperator_mem_compact D d.V d.right d.inner d.closed d.positive hT
    (d.adjoint a)

omit [TopologicalSpace G] [CStarRing A] in
theorem restrictedCompact_equivariance (g : G) (a : A) :
    ((d.stageTranslate δ hδ g d.restrictedOperator.val - d.restrictedOperator.val) *
      d.stageRepresentation a) ∈ d.hilbert.compactOperators := by
  let T := (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a
  have hT : MapsTo T (d.V : Set c.E.hilbert.V) (d.V : Set c.E.hilbert.V) :=
    fun _ hx => d.V.sub_mem (d.act g (d.op (d.act g⁻¹ (d.rep a hx)))) (d.op (d.rep a hx))
  exact c.E.hilbert.restrictOperator_mem_compact D d.V d.right d.inner d.closed d.positive hT
    (d.equivariance g a)

def cycle (hCount : d.hilbert.CountablyGenerated) : KasparovCycle α δ where
  E := d.equivariantHilbert δ hδ
  countablyGenerated := hCount
  grading := d.restrictedGrading
  grading_star := d.restrictedGrading_star
  grading_square := d.restrictedGrading_square
  grading_equivariant := d.restrictedGrading_equivariant δ hδ
  representation := d.stageRepresentation
  representation_star := c.restrictedRepresentation_star d.V d.rep D d.closed d.right d.inner d.positive
  representation_bound := c.restrictedRepresentation_bound d.V d.rep
  representation_even := d.restrictedRepresentation_even
  representation_equivariant := d.restrictedRepresentation_equivariant δ hδ
  operator := d.restrictedOperator
  operator_odd := d.restrictedOperator_odd
  compact_commutator := d.restrictedCompact_commutator
  compact_square := d.restrictedCompact_square
  compact_adjoint := d.restrictedCompact_adjoint
  compact_equivariance := d.restrictedCompact_equivariance δ hδ

omit [CStarRing A] in
theorem continuous_equivarianceDefect (a : A)
    (hc : Continuous (fun g : G => (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a)) :
    Continuous (fun g : G => (d.stageTranslate δ hδ g d.restrictedOperator.val - d.restrictedOperator.val) *
      d.stageRepresentation a) := by
  let T (g : G) := (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a
  have hT (g : G) : MapsTo (T g) (d.V : Set c.E.hilbert.V) (d.V : Set c.E.hilbert.V) :=
    fun _ hx => d.V.sub_mem (d.act g (d.op (d.act g⁻¹ (d.rep a hx)))) (d.op (d.rep a hx))
  let P (g : G) : c.E.hilbert.preservingOperators d.V := ⟨T g,hT g⟩
  have hP : Continuous P := hc.subtype_mk _
  exact (c.E.hilbert.restrictOperatorL d.V).continuous.comp hP

end RestrictionData

end Bost.Analytic.KasparovCycle

namespace Bost.Analytic.ContinuousKasparovCycle

variable {𝕜 : Type} {G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : ContinuousKasparovCycle α β)
  {D : NonUnitalStarSubalgebra 𝕜 B} [StarModule 𝕜 D]

local instance : CStarRing D where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

variable
  {δ : IsometricAction 𝕜 G D} [δ.StronglyContinuous]
  (d : c.toKasparovCycle.RestrictionData D) (hδ : ∀ g b, (δ g b).val = β g b.val)

def restrictCycle (hCount : d.hilbert.CountablyGenerated) : ContinuousKasparovCycle α δ where
  toKasparovCycle := d.cycle δ hδ hCount
  continuous_domain := c.continuous_domain
  continuous_codomain := inferInstance
  continuous_module := by
    constructor
    intro x
    exact (c.continuous_module.continuous_orbit x.val).subtype_mk _
  continuous_equivariance_defect a := d.continuous_equivarianceDefect δ hδ a
    (c.continuous_equivariance_defect a)

end Bost.Analytic.ContinuousKasparovCycle
