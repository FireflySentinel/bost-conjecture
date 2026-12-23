module

public import Bost.LocallyCompact.HaarConnectionTechnicalIdeal
public import Bost.Analytic.InternalTensorConnectionEquivariance

@[expose] public section

noncomputable section

namespace Bost.Analytic.KasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalCStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    (c : KasparovCycle β γ) (hunit : c.representation 1=1) (d : KasparovCycle α β)

local notation "M" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit (M)
local notation "ET" => c.equivariantInternalTensor hunit d.E
local notation "D" => HilbertModule.adjointable (T)
local notation "J" => HilbertModule.compactClosedStarIdeal (T)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "amp" => c.completedAmplificationHom hunit (M)
local notation "τ" => c.tensorConjugation hunit d
local notation "σ" => EquivariantHilbertModule.conjugationStarAlgHom d.E

local instance tensorLocalizationAdjointableOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance tensorLocalizationAdjointableStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _

abbrev tensorConnectionColumn (x : (M).V) : (N).V →L[ℂ] (T).V := c.tensorCreation hunit (M) x

def IsTensorConnection (Q : D) : Prop :=
  ∀ x, Q.val.comp (tensorConnectionColumn c hunit d x)-
    (tensorConnectionColumn c hunit d (d.grading.val x)).comp c.operator.val ∈ (N).mixedCompactOperators (T)


omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem translate_inverse_amplification (g : G) (S : (M).adjointable) :
    (τ) g ((amp) ((σ) g⁻¹ S))=(amp) S := by
  have h := c.completedAmplification_translate_adjointable hunit d.E g ((σ) g⁻¹ S)
  have h' : d.E.translate g ((σ) g⁻¹ S)=S := by
    change d.E.translate g (d.E.translate g⁻¹ S)=S
    rw [← d.E.adjointableTranslate_assoc,mul_inv_cancel,d.E.adjointableTranslate_one]
  exact h.trans (congrArg (amp) h')

theorem translated_amplification_positive_defect_compact (Q : D)
    (hQ : c.IsTensorConnection hunit d Q) (g : G) (S : (M).adjointable) (hS : S.val ∈ (M).compactOperators) :
    (((τ) g Q)*((τ) g Q)-1)*(amp) S ∈ (T).compactIdeal := by
  let S' := (σ) g⁻¹ S
  have hS' : S'.val ∈ (M).compactOperators := d.E.translate_mem_compact _ hS
  have h := c.compact_connectionSquare_after_amplification hunit (M) d.grading Q hQ d.grading_square S' hS'
  have hx : (((Q*Q-1)*(amp) S').val) ∈ (T).compactOperators := h
  have hx' : (τ) g ((Q*Q-1)*(amp) S') ∈ (T).compactIdeal :=
    ((T).mem_compactIdeal _).mpr ((ET).translate_mem_compact g hx)
  simpa only [map_mul,map_sub,map_one,show (τ) g ((amp) S')=(amp) S from
    c.translate_inverse_amplification hunit d g S] using hx'

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem translated_amplification_difference_compact (Q : D)
    (hQ : c.IsTensorConnection hunit d Q) (g h : G) (S : (M).adjointable) (hS : S.val ∈ (M).compactOperators) :
    ((τ) g Q-(τ) h Q)*(amp) S ∈ (T).compactIdeal := by
  have h₁ : ((τ) g Q-Q)*(amp) S ∈ (T).compactIdeal :=
    ((T).mem_compactIdeal _).mpr (c.compact_connectionEquivariance_after_amplification hunit d Q hQ g S hS)
  have h₂ : ((τ) h Q-Q)*(amp) S ∈ (T).compactIdeal :=
    ((T).mem_compactIdeal _).mpr (c.compact_connectionEquivariance_after_amplification hunit d Q hQ h S hS)
  rw [show ((τ) g Q-(τ) h Q)*(amp) S = (((τ) g Q-Q)*(amp) S)-(((τ) h Q-Q)*(amp) S) by noncomm_ring]
  exact (T).compactIdeal.sub_mem h₁ h₂

theorem translated_amplification_commutator_compact (Q : D)
    (hQ : c.IsTensorConnection hunit d Q) (g : G) (o : Bool) (U : (M).adjointable)
    (hU : d.grading*U=gradedSign o (U*d.grading)) (S : (M).adjointable) (hS : S.val ∈ (M).compactOperators) :
    gradedConnectionCommutator o ((τ) g Q) ((amp) U)*(amp) S ∈ (T).compactIdeal := by
  let S' := (σ) g⁻¹ S
  let U' := (σ) g⁻¹ U
  have hS' : S'.val ∈ (M).compactOperators := d.E.translate_mem_compact _ hS
  have hΓ : (σ) g⁻¹ d.grading=d.grading := d.grading_equivariant _
  have hU' : d.grading*U'=gradedSign o (U'*d.grading) := by
    cases o <;> simpa only [U',gradedSign,ite_true,ite_false,Bool.false_eq_true,map_mul,map_neg,hΓ]
      using congrArg ((σ) g⁻¹) hU
  have hx : gradedConnectionCommutator o Q ((amp) U')*(amp) S' ∈ (T).compactIdeal := by
    apply ((T).mem_compactIdeal _).mpr
    cases o with
    | false =>
      have h : d.grading*U'=(1 : ℂ) • (U'*d.grading) := by simpa [gradedSign] using hU'
      have hc := c.compact_connectionCommutator_after_amplification hunit (M) d.grading Q hQ U' 1 h S' hS'
      change ((Q*(amp) U'-(1 : ℂ) • ((amp) U'*Q))*(amp) S').val ∈ (T).compactOperators at hc
      simpa only [gradedConnectionCommutator,gradedSign,ite_false,Bool.false_eq_true,one_smul] using hc
    | true =>
      have h : d.grading*U'=(-1 : ℂ) • (U'*d.grading) := by simpa [gradedSign] using hU'
      have hc := c.compact_connectionCommutator_after_amplification hunit (M) d.grading Q hQ U' (-1) h S' hS'
      change ((Q*(amp) U'-(-1 : ℂ) • ((amp) U'*Q))*(amp) S').val ∈ (T).compactOperators at hc
      simpa only [gradedConnectionCommutator,gradedSign,ite_true,neg_one_smul] using hc
  have hx' : (τ) g (gradedConnectionCommutator o Q ((amp) U')*(amp) S') ∈ (T).compactIdeal :=
    ((T).mem_compactIdeal _).mpr ((ET).translate_mem_compact g (((T).mem_compactIdeal _).mp hx))
  have hU'' : (τ) g ((amp) U')=(amp) U := c.translate_inverse_amplification hunit d g U
  have hS'' : (τ) g ((amp) S')=(amp) S := c.translate_inverse_amplification hunit d g S
  cases o <;> simpa only [gradedConnectionCommutator,gradedSign,ite_true,ite_false,Bool.false_eq_true,
    map_mul,map_sub,map_neg,hS'',hU''] using hx'

theorem amplifiedCompact_mem_tensorConnectionCalkinRightIdeal (Q : D)
    (hQ : c.IsTensorConnection hunit d Q) (S : (M).adjointable) (hS : S.val ∈ (M).compactOperators) :
    (q) ((amp) S) ∈ (c.tensorConnectionCalkinRightIdeal hunit d Q).submodule := by
  let φ := (q).comp (amp)
  let Q' (g : G) := (q) ((τ) g Q)
  change φ S ∈ connectionAnnihilator φ d.grading Q'
  rw [mem_connectionAnnihilator]
  have hU (U : (M).adjointable) : (U*S).val ∈ (M).compactOperators :=
    ((M).mem_compactIdeal _).mp ((M).compactIdeal.mul_mem_left _ _ (((M).mem_compactIdeal _).mpr hS))
  refine ⟨fun g U => ?_,fun g h U => ?_, fun g o V U hV => ?_⟩
  · rw [← map_mul]
    exact by simpa only [φ,Q',map_mul,map_sub,map_one,StarAlgHom.comp_apply] using
      (J).quotientStarHom_eq_zero.mpr (c.translated_amplification_positive_defect_compact hunit d Q hQ g (U*S) (hU U))
  · rw [← map_mul]
    exact by simpa only [φ,Q',map_mul,map_sub,StarAlgHom.comp_apply] using
      (J).quotientStarHom_eq_zero.mpr (c.translated_amplification_difference_compact hunit d Q hQ g h (U*S) (hU U))
  · rw [← map_mul]
    have h := (J).quotientStarHom_eq_zero.mpr
      (c.translated_amplification_commutator_compact hunit d Q hQ g o V hV (U*S) (hU U))
    cases o <;> simpa only [φ,Q',gradedConnectionCommutator,gradedSign,ite_true,ite_false,Bool.false_eq_true,
      map_mul,map_sub,map_neg,StarAlgHom.comp_apply] using h

theorem amplifiedCompact_mem_tensorConnectionNormalizerIdeal (Q : D)
    (hQ : c.IsTensorConnection hunit d Q) (S : (M).adjointable) (hS : S.val ∈ (M).compactOperators)
    (hS' : (amp) S ∈ (ET).normContinuousEndomorphisms) :
    (⟨(ET).mkNormContinuousEndomorphism ((amp) S) hS',
      c.tensorConnectionNormalizer_amplification hunit d Q S hS'⟩ :
        (c.tensorConnectionRightIdeal hunit d Q).normalizer) ∈
      (c.tensorConnectionRightIdeal hunit d Q).normalizerIdeal.ideal := by
  rw [ClosedRightIdeal.mem_normalizerIdeal]
  refine ⟨c.amplifiedCompact_mem_tensorConnectionCalkinRightIdeal hunit d Q hQ S hS,?_⟩
  change (q) (star ((amp) S)) ∈ (c.tensorConnectionCalkinRightIdeal hunit d Q).submodule
  rw [← map_star]
  exact c.amplifiedCompact_mem_tensorConnectionCalkinRightIdeal hunit d Q hQ (star S)
    (((M).mem_compactIdeal _).mp ((M).compactClosedStarIdeal.star_mem (((M).mem_compactIdeal _).mpr hS)))

end Bost.Analytic.KasparovCycle
