module

public import Bost.LocallyCompact.InducedKasparovOperators
public import Bost.LocallyCompact.HaarDescentCompactKernel
public import Bost.LocallyCompact.KasparovGroupRestriction

@[expose] public section

noncomputable section
open ZeroAtInftyContinuousMap ContinuousLinearMap
open scoped ZeroAtInfty

namespace Bost.Analytic.ContinuousKasparovCycle


variable {𝕜 G X A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] [Countable X]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B] [CompleteSpace B]
    (o : X) (s : X → G) (hs : ∀ x, s x • o = x)
    {α : IsometricAction 𝕜 (MulAction.stabilizer G o) A} {β : IsometricAction 𝕜 (MulAction.stabilizer G o) B}
    (c : ContinuousKasparovCycle α β)

local notation "M" => c.E.hilbert
local notation "N" => c.E.inducedEquivariantModule o s hs
local notation "ρ" => HilbertModule.inducedCoefficientRepresentation c.E.hilbert c.representation c.representation_bound
local notation "F" => HilbertModule.inducedConstantAdjointable (X := X) c.E.hilbert c.operator
local notation "Γ" => HilbertModule.inducedConstantAdjointable (X := X) c.E.hilbert c.grading

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
omit [Countable X] [CStarRing A] [CompleteSpace B] in
theorem induced_commutator (a : C₀(X, A)) :
    (F).val * ρ a - ρ a * (F).val ∈ (N).hilbert.compactOperators := by
  let T (x : X) := c.operator.val * c.representation (a x) - c.representation (a x) * c.operator.val
  have hT (x : X) : ‖T x‖ ≤ (2 * ‖c.operator.val‖) * ‖a x‖ := by
    calc
      _ ≤ ‖c.operator.val‖ * ‖c.representation (a x)‖ + ‖c.representation (a x)‖ * ‖c.operator.val‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖c.operator.val‖ * ‖a x‖ + ‖a x‖ * ‖c.operator.val‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (c.representation_bound _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (c.representation_bound _) (norm_nonneg _))
      _ = _ := by ring
  exact (M).inducedOperator_mem_compact_of_bound T (fun x => c.compact_commutator (a x)) a _ hT _ (fun v x => by
    simp only [_root_.mul_apply_eq_comp, _root_.sub_apply, ZeroAtInftyContinuousMap.sub_apply,
      HilbertModule.inducedConstantAdjointable_val, HilbertModule.inducedConstantOperator_apply,
      HilbertModule.inducedCoefficientRepresentation_apply, T])

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
omit [Countable X] [CStarRing A] [CompleteSpace B] in
theorem induced_square (a : C₀(X, A)) : (((F).val * (F).val - 1) * ρ a) ∈ (N).hilbert.compactOperators := by
  let d := c.operator.val * c.operator.val - 1
  let T (x : X) := d * c.representation (a x)
  have hT (x : X) : ‖T x‖ ≤ ‖d‖ * ‖a x‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (c.representation_bound _) (norm_nonneg d))
  exact (M).inducedOperator_mem_compact_of_bound T (fun x => c.compact_square (a x)) a _ hT _ (fun v x => by
    simp only [_root_.mul_apply_eq_comp, _root_.sub_apply, ZeroAtInftyContinuousMap.sub_apply,
      _root_.one_apply_eq_self, HilbertModule.inducedConstantAdjointable_val,
      HilbertModule.inducedConstantOperator_apply, HilbertModule.inducedCoefficientRepresentation_apply, T, d])

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
omit [Countable X] [CStarRing A] [CompleteSpace B] in
theorem induced_adjoint (a : C₀(X, A)) :
    (((F).val - (@star _ ((M).inducedSectionAdjointableStarRing (X := X)).toStarMul.toInvolutiveStar.toStar F).val) *
      ρ a) ∈ (N).hilbert.compactOperators := by
  rw [(M).inducedConstantAdjointable_star]
  let d := c.operator.val - (star c.operator).val
  let T (x : X) := d * c.representation (a x)
  have hT (x : X) : ‖T x‖ ≤ ‖d‖ * ‖a x‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (c.representation_bound _) (norm_nonneg d))
  exact (M).inducedOperator_mem_compact_of_bound T (fun x => c.compact_adjoint (a x)) a _ hT _ (fun v x => by
    simp only [_root_.mul_apply_eq_comp, _root_.sub_apply, ZeroAtInftyContinuousMap.sub_apply,
      HilbertModule.inducedConstantAdjointable_val, HilbertModule.inducedConstantOperator_apply,
      HilbertModule.inducedCoefficientRepresentation_apply, T, d])

def inducedEquivarianceCoefficient (a : C₀(X, A)) (g : G) (x : X) : (M).compactOperators :=
  ⟨(c.E.translateMap (inducedCocycle o s hs g x) c.operator.val - c.operator.val) * c.representation (a x),
    c.compact_equivariance (inducedCocycle o s hs g x) (a x)⟩

omit [IsTopologicalGroup G] [DiscreteTopology X] [ContinuousSMul G X] [Countable X] [CStarRing A]
    [CompleteSpace B] in
theorem inducedEquivarianceCoefficient_norm_le (a : C₀(X, A)) (g : G) (x : X) :
    ‖c.inducedEquivarianceCoefficient o s hs a g x‖ ≤ (2 * ‖c.operator.val‖) * ‖a x‖ := by
  let translated : (M).V →L[𝕜] (M).V := c.E.translateMap (inducedCocycle o s hs g x) c.operator.val
  let d : (M).V →L[𝕜] (M).V := translated - c.operator.val
  have htranslated : ‖translated‖ ≤ ‖c.operator.val‖ :=
    c.E.norm_translateMap_apply_le (inducedCocycle o s hs g x) c.operator.val
  have hd : ‖d‖ ≤ 2 * ‖c.operator.val‖ := calc
    ‖d‖ ≤ ‖translated‖ + ‖c.operator.val‖ := norm_sub_le translated c.operator.val
    _ ≤ ‖c.operator.val‖ + ‖c.operator.val‖ := add_le_add htranslated le_rfl
    _ = 2 * ‖c.operator.val‖ := (two_mul _).symm
  change ‖d * c.representation (a x)‖ ≤ _
  exact (norm_mul_le d (c.representation (a x))).trans
    (mul_le_mul hd (c.representation_bound (a x)) (norm_nonneg (c.representation (a x)))
      (mul_nonneg two_pos.le (norm_nonneg c.operator.val)))

def inducedEquivarianceField (a : C₀(X, A)) (g : G) : C₀(X, ↥(M).compactOperators) :=
  HilbertModule.sectionOfNormBound (c.inducedEquivarianceCoefficient o s hs a g) a (2 * ‖c.operator.val‖)
    (c.inducedEquivarianceCoefficient_norm_le o s hs a g)

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
omit [Countable X] [CStarRing A] [CompleteSpace B] in
theorem induced_equivariance_eq (g : G) (a : C₀(X, A)) :
    (((N).translateMap g (F).val - (F).val) * ρ a) = (M).inducedCompactFieldOperator (c.inducedEquivarianceField o s hs a g) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro x
  simp only [_root_.mul_apply_eq_comp, _root_.sub_apply, ZeroAtInftyContinuousMap.sub_apply]
  rw [c.E.inducedEquivariantModule_translateMap_apply o s hs g (F).val (fun _ => c.operator.val)
    (fun _ _ => rfl)]
  simp only [HilbertModule.inducedCoefficientRepresentation_apply, HilbertModule.inducedConstantAdjointable_val,
    HilbertModule.inducedConstantOperator_apply, HilbertModule.inducedCompactFieldOperator_apply]
  rfl

omit [Countable X] [CStarRing A] [CompleteSpace B] in
theorem induced_equivariance_continuous (a : C₀(X, A)) :
    Continuous (fun g : G => ((N).translateMap g (F).val - (F).val) * ρ a) := by
  let T (g : G) (x : X) := c.inducedEquivarianceCoefficient o s hs a g x
  have hT (x : X) : Continuous (fun g : G => T g x) :=
    ((c.continuous_equivariance_defect (a x)).comp (continuous_inducedCocycle o s hs x)).subtype_mk _
  have h := HilbertModule.continuous_sectionOfNormBound T hT a (2 * ‖c.operator.val‖) (by positivity)
    (c.inducedEquivarianceCoefficient_norm_le o s hs a)
  have he : Continuous (fun g => (M).inducedCompactFieldOperator (c.inducedEquivarianceField o s hs a g)) :=
    (M).continuous_inducedCompactFieldOperator.comp h
  exact he.congr (fun g => (c.induced_equivariance_eq o s hs g a).symm)

def induceOnDiscreteCosets : ContinuousKasparovCycle (inducedAction o s hs α) (inducedAction o s hs β) := by
  letI : α.StronglyContinuous := c.continuous_domain
  letI : β.StronglyContinuous := c.continuous_codomain
  letI : c.E.StronglyContinuous := c.continuous_module
  letI : Nonempty X := ⟨o⟩
  refine { E := N
           countablyGenerated := (M).inducedSectionHilbertModule_countablyGenerated c.countablyGenerated
           grading := Γ
           grading_star := ((M).inducedConstantAdjointable_star c.grading).trans
             (congrArg ((M).inducedConstantAdjointable (X := X)) c.grading_star)
           grading_square := ?_
           grading_equivariant := ?_
           representation := ρ
           representation_star := ?_
           representation_bound := (M).inducedCoefficientRepresentation_norm_le _ _
           representation_even := ?_
           representation_equivariant := ?_
           operator := F
           operator_odd := ?_
           compact_commutator := c.induced_commutator o s hs
           compact_square := c.induced_square o s hs
           compact_adjoint := c.induced_adjoint o s hs
           compact_equivariance := fun g a => by
             rw [c.induced_equivariance_eq o s hs g a]
             exact (M).inducedCompactFieldOperator_mem_compact (c.inducedEquivarianceField o s hs a g)
           continuous_domain := inducedAction_stronglyContinuous o s hs α
           continuous_codomain := inducedAction_stronglyContinuous o s hs β
           continuous_module := c.E.inducedEquivariantModule_stronglyContinuous o s hs
           continuous_equivariance_defect := c.induced_equivariance_continuous o s hs }
  · apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact congrArg (fun R : (M).adjointable => R.val (v x)) c.grading_square
  · intro g
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change (N).translateMap g (Γ).val v x = c.grading.val (v x)
    rw [c.E.inducedEquivariantModule_translateMap_apply o s hs g (Γ).val (fun _ => c.grading.val) (fun _ _ => rfl)]
    exact congrArg (fun R : (M).adjointable => R.val (v x)) (c.grading_equivariant (inducedCocycle o s hs g x))
  · intro a v w
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact c.representation_star (a x) (v x) (w x)
  · intro a
    apply ContinuousLinearMap.ext
    intro v
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact congrArg (fun R : (M).V →L[𝕜] (M).V => R (v x)) (c.representation_even (a x))
  · intro g a
    apply ContinuousLinearMap.ext
    intro v
    apply ZeroAtInftyContinuousMap.ext
    intro x
    rw [c.E.inducedEquivariantModule_translateMap_apply o s hs g _ (fun y => c.representation (a y)) (fun _ _ => rfl)]
    change c.E.translateMap (inducedCocycle o s hs g x) (c.representation (a (g⁻¹ • x))) (v x) =
      c.representation (α (inducedCocycle o s hs g x) (a (g⁻¹ • x))) (v x)
    exact congrArg (fun R : (M).V →L[𝕜] (M).V => R (v x))
      (c.representation_equivariant (inducedCocycle o s hs g x) (a (g⁻¹ • x)))
  · apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact congrArg (fun R : (M).adjointable => R.val (v x)) c.operator_odd

omit [CompleteSpace B] in
theorem induceOnDiscreteCosets_degenerate (hc : c.toKasparovCycle.Degenerate) :
    (c.induceOnDiscreteCosets o s hs).toKasparovCycle.Degenerate := by
  obtain ⟨hcomm, hsq, hadj, heq⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    change (F).val * ρ a = ρ a * (F).val
    apply ContinuousLinearMap.ext
    intro v
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact DFunLike.congr_fun (hcomm (a x)) (v x)
  · intro a
    change ((F).val * (F).val - 1) * ρ a = 0
    apply ContinuousLinearMap.ext
    intro v
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact DFunLike.congr_fun (hsq (a x)) (v x)
  · intro a
    change ((F).val - (star F).val) * ρ a = 0
    rw [(M).inducedConstantAdjointable_star]
    apply ContinuousLinearMap.ext
    intro v
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact DFunLike.congr_fun (hadj (a x)) (v x)
  · intro g a
    change ((N).translateMap g (F).val - (F).val) * ρ a = 0
    rw [c.induced_equivariance_eq o s hs]
    apply ContinuousLinearMap.ext
    intro v
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact DFunLike.congr_fun (heq (inducedCocycle o s hs g x) (a x)) (v x)

end Bost.Analytic.ContinuousKasparovCycle

namespace Bost.Analytic.ContinuousKasparovCycle

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B] [CompleteSpace B]
    (U : OpenSubgroup G) {α : IsometricAction 𝕜 U A} {β : IsometricAction 𝕜 U B}

def induceOpenSubgroup (c : ContinuousKasparovCycle α β) :
    ContinuousKasparovCycle (openInducedAction U α) (openInducedAction U β) := by
  letI : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  letI : Countable (G ⧸ U.toSubgroup) := countable_of_Lindelof_of_discrete
  let c' := c.pullbackGroup (openCosetStabilizerEquiv U).toMonoidHom (continuous_openCosetStabilizerEquiv U)
  exact c'.induceOnDiscreteCosets (openCosetBase U) (openCosetRepresentative U) (openCosetRepresentative_smul U)

omit [CompleteSpace B] in
theorem induceOpenSubgroup_degenerate {c : ContinuousKasparovCycle α β} (hc : c.toKasparovCycle.Degenerate) :
    (c.induceOpenSubgroup U).toKasparovCycle.Degenerate := by
  let : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  let : Countable (G ⧸ U.toSubgroup) := countable_of_Lindelof_of_discrete
  let q := (openCosetStabilizerEquiv U).toMonoidHom
  let c' := c.pullbackGroup q (continuous_openCosetStabilizerEquiv U)
  exact c'.induceOnDiscreteCosets_degenerate (openCosetBase U) (openCosetRepresentative U)
    (openCosetRepresentative_smul U) (hc.pullbackGroup q)

end Bost.Analytic.ContinuousKasparovCycle
