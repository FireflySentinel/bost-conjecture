module

public import Bost.LocallyCompact.HaarConnectionCompactLocalization
public import Bost.LocallyCompact.InternalTensorCycleCarrier
public import Bost.Analytic.HilbertModuleCompactSeparable

@[expose] public section

noncomputable section
open TopologicalSpace

namespace Bost.Analytic.KasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalCStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    (c : KasparovCycle β γ) (hunit : c.representation 1=1) (d : KasparovCycle α β)

local notation "M" => d.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit (M)
local notation "ET" => c.equivariantInternalTensor hunit d.E
local notation "D" => HilbertModule.adjointable (T)
local notation "ι" => c.tensorNormContinuousInclusion hunit d
local notation "J" => HilbertModule.compactClosedStarIdeal (T)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "amp" => c.completedAmplificationHom hunit (M)
local notation "P" => (amp) d.operator
local notation "π" => c.internalTensorRepresentation hunit d
local notation "τ" => c.tensorConjugation hunit d
local notation "H" => c.tensorConnectionRightIdeal hunit d

local instance tensorGeneratorAdjointableOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance tensorGeneratorAdjointableStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _


omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem continuous_amplification : Continuous ((amp) : (M).adjointable → D) :=
  ((amp).toAlgHom.toLinearMap.mkContinuous 1 (fun x =>
    (NonUnitalStarAlgHom.norm_apply_le (amp) x).trans_eq (one_mul _).symm)).continuous

theorem normContinuous_amplification (S : (M).adjointable) (hS : S ∈ d.E.normContinuousEndomorphisms) :
    (amp) S ∈ (ET).normContinuousEndomorphisms :=
  ((c.continuous_amplification hunit d).comp hS).congr
    (fun g => (c.completedAmplification_translate_adjointable hunit d.E g S).symm)

def tensorConnectionAmplifiedElement (Q : D) (S : (M).adjointable)
    (hS : S ∈ d.E.normContinuousEndomorphisms) : (H Q).normalizer :=
  ⟨(ET).mkNormContinuousEndomorphism ((amp) S) (c.normContinuous_amplification hunit d S hS),
    c.tensorConnectionNormalizer_amplification hunit d Q S (c.normContinuous_amplification hunit d S hS)⟩

def tensorConnectionNormalizerInclusion (Q : D) : (H Q).normalizer →⋆ₐ[ℂ] D :=
  (ι).comp (IsometricAction.starSubalgebraInclusion (H Q).normalizer)

@[simp] theorem tensorConnectionNormalizerInclusion_amplified (Q : D) (S : (M).adjointable)
    (hS : S ∈ d.E.normContinuousEndomorphisms) :
    c.tensorConnectionNormalizerInclusion hunit d Q (c.tensorConnectionAmplifiedElement hunit d Q S hS) = (amp) S := rfl

def tensorConnectionNormalizerElement (Q : D) (hQ : IsSelfAdjoint Q) (hQC : Q ∈ (ET).normContinuousEndomorphisms) :
    (H Q).normalizer :=
  ⟨(ET).mkNormContinuousEndomorphism Q hQC,c.tensorConnectionNormalizer_connection hunit d Q hQ hQC⟩

@[simp] theorem tensorConnectionNormalizerInclusion_connection (Q : D) (hQ : IsSelfAdjoint Q)
    (hQC : Q ∈ (ET).normContinuousEndomorphisms) :
    c.tensorConnectionNormalizerInclusion hunit d Q (c.tensorConnectionNormalizerElement hunit d Q hQ hQC)=Q := rfl

abbrev amplifiedCompactsInNormalizer [d.E.StronglyContinuous] (Q : D) (S : (M).compactIdeal) :
    (H Q).normalizer :=
  c.tensorConnectionAmplifiedElement hunit d Q S.val (d.E.mem_normContinuousEndomorphisms_of_compact
    (((M).mem_compactIdeal _).mp S.property))

def tensorConnectionCompactGenerators [d.E.StronglyContinuous] (Q : D) : Set (H Q).normalizer :=
  Set.range (c.amplifiedCompactsInNormalizer hunit d Q)

theorem tensorConnectionCompactGenerators_separable [d.E.StronglyContinuous] [SeparableSpace (M).V] (Q : D) :
    TopologicalSpace.IsSeparable (c.tensorConnectionCompactGenerators hunit d Q) := by
  letI : TopologicalSpace.SeparableSpace (M).compactIdeal := ((M).compactIdeal_isSeparable).separableSpace
  apply TopologicalSpace.isSeparable_range
  exact (((c.continuous_amplification hunit d).comp continuous_subtype_val).subtype_mk _).subtype_mk _

theorem tensorConnectionCompactGenerators_nonempty [d.E.StronglyContinuous] (Q : D) :
    (c.tensorConnectionCompactGenerators hunit d Q).Nonempty :=
  ⟨_,Set.mem_range_self (0 : (M).compactIdeal)⟩

theorem tensorConnectionCompactGenerators_mem [d.E.StronglyContinuous] (Q : D)
    (hQ : c.IsTensorConnection hunit d Q) {z : (H Q).normalizer}
    (hz : z ∈ c.tensorConnectionCompactGenerators hunit d Q) : z ∈ (H Q).normalizerIdeal.ideal := by
  obtain ⟨S,rfl⟩ := hz
  exact c.amplifiedCompact_mem_tensorConnectionNormalizerIdeal hunit d Q hQ S.val
    (((M).mem_compactIdeal _).mp S.property) _

theorem tensorConnectionCompactGenerators_lift [d.E.StronglyContinuous] (Q : D)
    (S : (M).adjointable) (hS : S.val ∈ (M).compactOperators) :
    ∃ z ∈ c.tensorConnectionCompactGenerators hunit d Q,
      c.tensorConnectionNormalizerInclusion hunit d Q z=(amp) S :=
  ⟨_,Set.mem_range_self (⟨S,((M).mem_compactIdeal _).mpr hS⟩ : (M).compactIdeal),rfl⟩

def tensorConnectionDefects (Q : D) : Set D :=
  ({Q*Q-1,P*Q+Q*P} : Set D) ∪
    Set.range (fun g : G => (τ) g Q-Q) ∪ Set.range (fun a : A => Q*(π) a-(π) a*Q)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem tensorConnectionDefects_nonempty (Q : D) : (c.tensorConnectionDefects hunit d Q).Nonempty :=
  ⟨Q*Q-1,Or.inl (Or.inl (Set.mem_insert _ _))⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem continuous_tensorRepresentation : Continuous ((π) : A → D) := by
  let f := (π)
  let fₗ : A →ₗ[ℂ] D := { toFun := f, map_add' := map_add f, map_smul' := map_smul f }
  exact (fₗ.mkContinuous 1 (fun x =>
    (NonUnitalStarAlgHom.norm_apply_le f x).trans_eq (one_mul _).symm)).continuous

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem internalTensorRepresentation_eq_amplification (a : A) :
    (π) a = (amp) (d.adjointableRepresentation a) := rfl

theorem tensorConnectionDefects_isSeparable [TopologicalSpace.SeparableSpace G] [TopologicalSpace.SeparableSpace A]
    (Q : D) (hQC : Q ∈ (ET).normContinuousEndomorphisms) :
    TopologicalSpace.IsSeparable (c.tensorConnectionDefects hunit d Q) := by
  exact (((Set.finite_singleton (P*Q+Q*P)).insert (Q*Q-1)).isSeparable.union
    (TopologicalSpace.isSeparable_range (hQC.sub continuous_const))).union
    (TopologicalSpace.isSeparable_range ((continuous_const.mul (c.continuous_tensorRepresentation hunit d)).sub
      ((c.continuous_tensorRepresentation hunit d).mul continuous_const)))

theorem tensorConnectionDefects_normContinuous [α.StronglyContinuous] (Q : D)
    (hQC : Q ∈ (ET).normContinuousEndomorphisms) (hPC : d.operator ∈ d.E.normContinuousEndomorphisms)
    {x : D} (hx : x ∈ c.tensorConnectionDefects hunit d Q) : x ∈ (ET).normContinuousEndomorphisms := by
  let S := (ET).normContinuousEndomorphisms
  have hPC' := c.normContinuous_amplification hunit d d.operator hPC
  change x ∈ (({Q*Q-1,P*Q+Q*P} : Set D) ∪ Set.range (fun g : G => (τ) g Q-Q)) ∪
    Set.range (fun a : A => Q*(π) a-(π) a*Q) at hx
  rcases hx with (hx|hx)|hx
  · rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact S.sub_mem (S.mul_mem hQC hQC) S.one_mem
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact S.add_mem (S.mul_mem hPC' hQC) (S.mul_mem hQC hPC')
  · obtain ⟨g,rfl⟩ := hx
    have h : (τ) g Q ∈ S := (hQC.comp (continuous_id.mul continuous_const)).congr
      (fun h => c.tensorConjugation_mul_apply hunit d h g Q)
    exact S.sub_mem h hQC
  · obtain ⟨a,rfl⟩ := hx
    have h : (π) a ∈ S := ((c.continuous_tensorRepresentation hunit d).comp
      (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a)).congr
      (fun g => (c.internalTensorRepresentation_equivariant hunit d g a).symm)
    exact S.sub_mem (S.mul_mem hQC h) (S.mul_mem h hQC)

theorem tensorConnectionDefect_annihilates (Q : D) (X : (J).Quotient)
    (hX : X ∈ (c.tensorConnectionCalkinRightIdeal hunit d Q).submodule)
    {x : D} (hx : x ∈ c.tensorConnectionDefects hunit d Q) : (q) x*X=0 := by
  let φ := (q).comp (amp)
  let Q' (g : G) := (q) ((τ) g Q)
  have h := (mem_connectionAnnihilator φ d.grading Q' X).mp hX
  have h1 : Q' 1=(q) Q := congrArg (q) (c.tensorConjugation_one_apply hunit d Q)
  have hφ : φ 1=1 := map_one φ
  change x ∈ (({Q*Q-1,P*Q+Q*P} : Set D) ∪ Set.range (fun g : G => (τ) g Q-Q)) ∪
    Set.range (fun a : A => Q*(π) a-(π) a*Q) at hx
  rcases hx with (hx|hx)|hx
  · rcases Set.mem_insert_iff.mp hx with rfl | hx
    · simpa only [map_mul,map_sub,map_one,h1,hφ,one_mul] using h.1 (1 : G) 1
    · rw [Set.mem_singleton_iff] at hx
      rw [hx,map_add,map_mul,map_mul,add_comm]
      simpa only [φ,StarAlgHom.comp_apply,gradedConnectionCommutator,gradedSign,ite_true,sub_neg_eq_add,
        h1,hφ,one_mul] using h.2.2 (1 : G) true d.operator 1 d.operator_odd
  · obtain ⟨g,rfl⟩ := hx
    simpa only [Q',map_sub,h1,hφ,one_mul] using h.2.1 g (1 : G) 1
  · obtain ⟨a,rfl⟩ := hx
    have he : d.grading*d.adjointableRepresentation a = d.adjointableRepresentation a*d.grading :=
      Subtype.ext (d.representation_even a)
    simpa only [φ,StarAlgHom.comp_apply,c.internalTensorRepresentation_eq_amplification hunit d,map_mul,map_sub,
      gradedConnectionCommutator,gradedSign,
      ite_false,Bool.false_eq_true,h1,hφ,one_mul] using
      h.2.2 (1 : G) false (d.adjointableRepresentation a) 1 he

theorem tensorConnectionDefect_star_square (Q : D) (hQ : IsSelfAdjoint Q) (Z : D)
    (hz' : (q) (star Z) ∈ (c.tensorConnectionCalkinRightIdeal hunit d Q).submodule) :
    (q) (star (Q*Q-1))*(q) (star Z)=0 := by
  have h := c.tensorConnectionDefect_annihilates hunit d Q _ hz' (x := Q*Q-1)
    (Or.inl (Or.inl (Set.mem_insert _ _)))
  have e : star (Q*Q-1) = Q*Q-1 := by rw [star_sub,star_one,star_mul,hQ.star_eq]
  rw [e]
  exact h

theorem tensorConnectionDefect_star_anticommutator (Q : D) (hQ : IsSelfAdjoint Q)
    (hP : IsSelfAdjoint d.operator) (Z : D)
    (hz' : (q) (star Z) ∈ (c.tensorConnectionCalkinRightIdeal hunit d Q).submodule) :
    (q) (star (P*Q+Q*P))*(q) (star Z)=0 := by
  have hP' := hP.map (amp)
  have h := c.tensorConnectionDefect_annihilates hunit d Q _ hz' (x := P*Q+Q*P)
    (Or.inl (Or.inl (Or.inr rfl)))
  have e : star (P*Q+Q*P) = P*Q+Q*P := by
    rw [star_add,star_mul,star_mul,hQ.star_eq,hP'.star_eq,add_comm]
  rw [e]
  exact h

theorem tensorConnectionDefect_star_translate (Q : D) (hQ : IsSelfAdjoint Q) (Z : D)
    (hz' : (q) (star Z) ∈ (c.tensorConnectionCalkinRightIdeal hunit d Q).submodule) (g : G) :
    (q) (star ((τ) g Q-Q))*(q) (star Z)=0 := by
  have h := c.tensorConnectionDefect_annihilates hunit d Q _ hz' (x := (τ) g Q-Q)
    (Or.inl (Or.inr (Set.mem_range_self g)))
  have e : star ((τ) g Q-Q) = (τ) g Q-Q := by rw [star_sub,← map_star ((τ) g) Q,hQ.star_eq]
  rw [e]
  exact h

theorem tensorConnectionDefect_star_commutator (Q : D) (hQ : IsSelfAdjoint Q) (Z : D)
    (hz' : (q) (star Z) ∈ (c.tensorConnectionCalkinRightIdeal hunit d Q).submodule) (a : A) :
    (q) (star (Q*(π) a-(π) a*Q))*(q) (star Z)=0 := by
  have h := c.tensorConnectionDefect_annihilates hunit d Q _ hz' (x := Q*(π) (star a)-(π) (star a)*Q)
    (Or.inr (Set.mem_range_self (star a)))
  have e : star (Q*(π) a-(π) a*Q) = -(Q*(π) (star a)-(π) (star a)*Q) := by
    rw [star_sub,star_mul,star_mul,hQ.star_eq,map_star (π) a,neg_sub]
  rw [e,map_neg,neg_mul,h,neg_zero]

theorem tensorConnectionDefect_star_annihilates (Q : D) (hQ : IsSelfAdjoint Q)
    (hP : IsSelfAdjoint d.operator) (Z : D)
    (hz' : (q) (star Z) ∈ (c.tensorConnectionCalkinRightIdeal hunit d Q).submodule)
    {x : D} (hx : x ∈ c.tensorConnectionDefects hunit d Q) : (q) (star x)*(q) (star Z)=0 := by
  change x ∈ (({Q*Q-1,P*Q+Q*P} : Set D) ∪ Set.range (fun g : G => (τ) g Q-Q)) ∪
    Set.range (fun a : A => Q*(π) a-(π) a*Q) at hx
  rcases hx with (hx|hx)|hx
  · rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact c.tensorConnectionDefect_star_square hunit d Q hQ Z hz'
    · rw [Set.mem_singleton_iff] at hx'
      rw [hx']
      exact c.tensorConnectionDefect_star_anticommutator hunit d Q hQ hP Z hz'
  · obtain ⟨g,rfl⟩ := hx
    exact c.tensorConnectionDefect_star_translate hunit d Q hQ Z hz' g
  · obtain ⟨a,rfl⟩ := hx
    exact c.tensorConnectionDefect_star_commutator hunit d Q hQ Z hz' a

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem calkin_mul_eq_zero_of_star (Z x : D) (hx' : (q) (star x)*(q) (star Z)=0) : (q) (Z*x)=0 := by
  simpa only [map_mul,map_star,star_mul,star_star,star_zero] using congrArg star hx'

theorem tensorConnectionCalkinIdeal_mul_defect (Q : D) (hQ : IsSelfAdjoint Q)
    (hP : IsSelfAdjoint d.operator) (Z : D)
    (hz' : (q) (star Z) ∈ (c.tensorConnectionCalkinRightIdeal hunit d Q).submodule)
    {x : D} (hx : x ∈ c.tensorConnectionDefects hunit d Q) : Z*x ∈ (T).compactIdeal :=
  (J).quotientStarHom_eq_zero.mp (c.calkin_mul_eq_zero_of_star hunit d Z x
    (c.tensorConnectionDefect_star_annihilates hunit d Q hQ hP Z hz' hx))

theorem tensorConnectionNormalizerIdeal_mul_defect (Q : D) (hQ : IsSelfAdjoint Q)
    (hP : IsSelfAdjoint d.operator) (z : (H Q).normalizer) (hz : z ∈ (H Q).normalizerIdeal.ideal)
    {x : D} (hx : x ∈ c.tensorConnectionDefects hunit d Q) :
    c.tensorConnectionNormalizerInclusion hunit d Q z*x ∈ (T).compactIdeal :=
  c.tensorConnectionCalkinIdeal_mul_defect hunit d Q hQ hP _ (((H Q).mem_normalizerIdeal z).mp hz).2 hx

end Bost.Analytic.KasparovCycle
