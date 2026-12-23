module

public import Bost.LocallyCompact.HaarConnectionGenerators
public import Bost.LocallyCompact.KasparovEquivariantSeparableSelection

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Analytic.KasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    [α.StronglyContinuous] (c : KasparovCycle β γ) (hunit : c.representation 1=1) (d : KasparovCycle α β)
    [c.E.StronglyContinuous] [d.E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ]

local notation "M" => d.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit (M)
local notation "ET" => c.equivariantInternalTensor hunit d.E
local notation "D" => HilbertModule.adjointable (T)
local notation "J" => HilbertModule.compactIdeal (T)
local notation "amp" => c.completedAmplificationHom hunit (M)
local notation "P" => (amp) d.operator
local notation "π" => c.internalTensorRepresentation hunit d
local notation "H" => c.tensorConnectionRightIdeal hunit d
local notation "ι" => c.tensorConnectionNormalizerInclusion hunit d
local notation "ξ" => c.tensorConnectionNormalizerAction hunit d
local notation "τ" => c.tensorConjugation hunit d

local instance tensorWeightAdjointableOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance tensorWeightAdjointableStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _
local instance tensorWeightAction : (ET).StronglyContinuous := c.equivariantInternalTensor_stronglyContinuous hunit d.E
local instance tensorWeightNormalizerOrder (Q : D) : PartialOrder (H Q).normalizer := CStarAlgebra.spectralOrder _
local instance tensorWeightNormalizerStarOrder (Q : D) : StarOrderedRing (H Q).normalizer := CStarAlgebra.spectralOrderedRing _


omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder B]
    [StarOrderedRing B] [α.StronglyContinuous] [d.E.StronglyContinuous] in
private theorem continuous_represented_coefficients : Continuous (d.adjointableRepresentation : A → (M).adjointable) :=
  let f := d.adjointableRepresentation
  let fₗ : A →ₗ[ℂ] (M).adjointable := { toFun := f, map_add' := map_add f, map_smul' := map_smul f }
  (fₗ.mkContinuous 1 (fun x =>
    (NonUnitalStarAlgHom.norm_apply_le f x).trans_eq (one_mul _).symm)).continuous

private theorem represented_coefficient_normContinuous (a : A) :
    d.adjointableRepresentation a ∈ d.E.normContinuousEndomorphisms := by
  have h := (continuous_represented_coefficients d).comp
    (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a)
  exact h.congr (fun g => Subtype.ext (d.representation_equivariant g a).symm)

private def tensorNormalizerRepresentation (Q : D) (a : A) : (H Q).normalizer :=
  c.tensorConnectionAmplifiedElement hunit d Q (d.adjointableRepresentation a)
    (represented_coefficient_normContinuous d a)

omit [c.E.StronglyContinuous] in
private theorem continuous_tensorNormalizerRepresentation (Q : D) :
    Continuous (c.tensorNormalizerRepresentation hunit d Q) := by
  have h : Continuous ((amp) : (M).adjointable → D) := by
    let f := (amp)
    exact (f.toAlgHom.toLinearMap.mkContinuous 1 (fun x =>
      (NonUnitalStarAlgHom.norm_apply_le f x).trans_eq (one_mul _).symm)).continuous
  exact ((h.comp (continuous_represented_coefficients d)).subtype_mk _).subtype_mk _

instance tensorNormalizerAction_preservesStar (Q : D) : ((ξ) Q).PreservesStar := by
  unfold tensorConnectionNormalizerAction
  infer_instance

instance tensorNormalizerAction_continuous (Q : D) : ((ξ) Q).StronglyContinuous := by
  unfold tensorConnectionNormalizerAction
  infer_instance

include μ in
theorem exists_haarTensorProductWeights [SeparableSpace A] [SeparableSpace (M).V] [SeparableSpace (T).V]
    (Q : D) (hConn : c.IsTensorConnection hunit d Q) (hQ : IsSelfAdjoint Q)
    (hQC : Q ∈ (ET).normContinuousEndomorphisms) (hP : IsSelfAdjoint d.operator)
    (hPC : d.operator ∈ d.E.normContinuousEndomorphisms) :
    ∃ m n : D, 0 ≤ m ∧ 0 ≤ n ∧ m+n=1 ∧
      Continuous (fun g : G => (ET).translate g m) ∧ Continuous (fun g : G => (ET).translate g n) ∧
      (∀ g, (τ) g m-m ∈ J ∧ (τ) g n-n ∈ J) ∧
      (∀ k : (M).adjointable, k.val ∈ (M).compactOperators → m*(amp) k ∈ J) ∧
      (∀ x ∈ c.tensorConnectionDefects hunit d Q, n*x ∈ J) ∧
      n*P-P*n ∈ J ∧ n*Q-Q*n ∈ J ∧ (∀ a : A, n*(π) a-(π) a*n ∈ J) := by
  let P₀ := c.tensorConnectionAmplifiedElement hunit d Q d.operator hPC
  let Q₀ := c.tensorConnectionNormalizerElement hunit d Q hQ hQC
  let f := c.tensorNormalizerRepresentation hunit d Q
  let F := c.tensorConnectionCompactGenerators hunit d Q
  let S := c.tensorConnectionDefects hunit d Q
  let V := ({P₀,Q₀} : Set (H Q).normalizer) ∪ Set.range f
  have hF := c.tensorConnectionCompactGenerators_separable hunit d Q
  have hS := c.tensorConnectionDefects_isSeparable hunit d Q hQC
  have hV : IsSeparable V := (((Set.finite_singleton Q₀).insert P₀).isSeparable).union
    (isSeparable_range (c.continuous_tensorNormalizerRepresentation hunit d Q))
  have h₀ : ∀ g z, (ι) Q ((ξ) Q g z)=(ET).translate g ((ι) Q z) := fun _ _ => rfl
  letI : SeparableSpace (ET).hilbert.V := inferInstanceAs (SeparableSpace (T).V)
  obtain ⟨n,m,hn,hm,hOne,hnC,hmC,hEq,hA,hB,hC⟩ := (ET).exists_haarTechnicalPartitionOn μ ((ξ) Q) ((ι) Q) h₀
    (H Q).normalizerIdeal (c.tensorConnectionNormalizerIdeal_invariant hunit d Q) F V S hF hV hS
    (c.tensorConnectionCompactGenerators_nonempty hunit d Q) ⟨P₀,Or.inl (Set.mem_insert _ _)⟩
    (c.tensorConnectionDefects_nonempty hunit d Q) (fun _ hx => c.tensorConnectionCompactGenerators_mem hunit d Q hConn hx)
    (fun z hz _ hx => c.tensorConnectionNormalizerIdeal_mul_defect hunit d Q hQ hP z hz hx)
    (fun _ hx => c.tensorConnectionDefects_normContinuous hunit d Q hQC hPC hx)
  refine ⟨m,n,hm,hn,(add_comm _ _).trans hOne,hmC,hnC,fun g => (hEq g).symm,?_,hB,
    hC P₀ (Or.inl (Set.mem_insert _ _)),hC Q₀ (Or.inl (Or.inr rfl)),?_⟩
  · intro k hk
    obtain ⟨z,hz,hze⟩ := c.tensorConnectionCompactGenerators_lift hunit d Q k hk
    rw [← hze]
    exact hA z hz
  · intro a
    exact hC (f a) (Or.inr (Set.mem_range_self a))

end Bost.Analytic.KasparovCycle
