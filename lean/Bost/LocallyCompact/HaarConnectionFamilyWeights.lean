module

public import Bost.LocallyCompact.HaarConnectionFamilyIdeal
public import Bost.LocallyCompact.HaarTensorProductWeights

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Analytic.KasparovCycle

variable {G A B C I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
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
local notation "J" => HilbertModule.compactClosedStarIdeal (T)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "amp" => c.completedAmplificationHom hunit (M)
local notation "P" => (amp) d.operator
local notation "π" => c.internalTensorRepresentation hunit d
local notation "τ" => c.tensorConjugation hunit d
local notation "ι" => c.tensorNormContinuousInclusion hunit d

local instance tensorFamilyAdjointableOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance tensorFamilyAdjointableStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _
local instance tensorFamilyModuleAction : (ET).StronglyContinuous :=
  c.equivariantInternalTensor_stronglyContinuous hunit d.E

variable (Q : I → (HilbertModule.adjointable (c.internalTensorHilbertModule hunit d.E.hilbert)))
local notation "H" => c.tensorConnectionFamilyRightIdeal hunit d Q
local notation "ξ" => c.tensorConnectionFamilyNormalizerAction hunit d Q
local instance tensorFamilyNormalizerOrder : PartialOrder (H).normalizer := CStarAlgebra.spectralOrder _
local instance tensorFamilyNormalizerStarOrder : StarOrderedRing (H).normalizer := CStarAlgebra.spectralOrderedRing _

instance tensorFamilyPreservesStar : (ξ).PreservesStar := by
  unfold tensorConnectionFamilyNormalizerAction
  infer_instance

instance tensorFamilyStronglyContinuous : (ξ).StronglyContinuous := by
  unfold tensorConnectionFamilyNormalizerAction
  infer_instance


private def liftedAmp (S : (M).adjointable) (hS : S ∈ d.E.normContinuousEndomorphisms) :
    (H).normalizer :=
  ⟨(ET).mkNormContinuousEndomorphism ((amp) S) (c.normContinuous_amplification hunit d S hS),
    c.tensorConnectionFamilyNormalizer_amplification hunit d Q S (c.normContinuous_amplification hunit d S hS)⟩

private def liftedQ (i : I) (hQ : IsSelfAdjoint (Q i)) (hC : Q i ∈ (ET).normContinuousEndomorphisms) :
    (H).normalizer :=
  ⟨(ET).mkNormContinuousEndomorphism (Q i) hC,c.tensorConnectionFamilyNormalizer_connection hunit d Q i hQ hC⟩

include μ in
theorem exists_haarConnectionFamilyWeights [Finite I] [Nonempty I]
    [SeparableSpace A] [SeparableSpace (M).V] [SeparableSpace (T).V]
    (hConn : ∀ i, c.IsTensorConnection hunit d (Q i))
    (hQ : ∀ i, IsSelfAdjoint (Q i)) (hQC : ∀ i, Q i ∈ (ET).normContinuousEndomorphisms)
    (hP : IsSelfAdjoint d.operator) (hPC : d.operator ∈ d.E.normContinuousEndomorphisms) :
    ∃ m n : D, 0 ≤ m ∧ 0 ≤ n ∧ m+n=1 ∧
      Continuous (fun g : G => (τ) g m) ∧ Continuous (fun g : G => (τ) g n) ∧
      (∀ g, (τ) g m-m ∈ (T).compactIdeal ∧ (τ) g n-n ∈ (T).compactIdeal) ∧
      (∀ k : (M).adjointable, k.val ∈ (M).compactOperators → m*(amp) k ∈ (T).compactIdeal) ∧
      (∀ i, ∀ x ∈ c.tensorConnectionDefects hunit d (Q i), n*x ∈ (T).compactIdeal) ∧
      (∀ i j, n*(Q i-Q j) ∈ (T).compactIdeal) ∧
      n*P-P*n ∈ (T).compactIdeal ∧
      (∀ i, n*Q i-Q i*n ∈ (T).compactIdeal) ∧ (∀ a : A, n*(π) a-(π) a*n ∈ (T).compactIdeal) := by
  let q₁ := d.adjointableRepresentation
  let q₁ₗ : A →ₗ[ℂ] (M).adjointable := {toFun := q₁,map_add' := map_add q₁,map_smul' := map_smul q₁}
  have hπ₁ : Continuous q₁ :=
    (q₁ₗ.mkContinuous 1 (fun a => (NonUnitalStarAlgHom.norm_apply_le q₁ a).trans_eq (one_mul _).symm)).continuous
  have hπC (a : A) : q₁ a ∈ d.E.normContinuousEndomorphisms :=
    (hπ₁.comp (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a)).congr
      (fun g => Subtype.ext (d.representation_equivariant g a).symm)
  let P₀ := c.liftedAmp hunit d Q d.operator hPC
  let Q₀ (i : I) := c.liftedQ hunit d Q i (hQ i) (hQC i)
  let π₀ (a : A) := c.liftedAmp hunit d Q (q₁ a) (hπC a)
  let liftCompact (S : (M).compactIdeal) := c.liftedAmp hunit d Q S.val
    (d.E.mem_normContinuousEndomorphisms_of_compact (((M).mem_compactIdeal _).mp S.property))
  let F := Set.range liftCompact
  let V := ({P₀} : Set (H).normalizer) ∪ Set.range Q₀ ∪ Set.range π₀
  let differences (ij : I × I) := Q ij.1-Q ij.2
  let S := (⋃ i, c.tensorConnectionDefects hunit d (Q i)) ∪ Set.range differences
  let ρ : (H).normalizer →⋆ₐ[ℂ] D := (ι).comp (IsometricAction.starSubalgebraInclusion (H).normalizer)
  have hAmp := c.continuous_amplification hunit d
  have hF : IsSeparable F := by
    letI : SeparableSpace (M).compactIdeal := ((M).compactIdeal_isSeparable).separableSpace
    exact isSeparable_range (((hAmp.comp continuous_subtype_val).subtype_mk _).subtype_mk _)
  have hV : IsSeparable V :=
    ((Set.finite_singleton P₀).isSeparable.union (Set.finite_range Q₀).isSeparable).union
      (isSeparable_range (((hAmp.comp hπ₁).subtype_mk _).subtype_mk _))
  have hS : IsSeparable S := (IsSeparable.iUnion
    (fun i => c.tensorConnectionDefects_isSeparable hunit d (Q i) (hQC i))).union
      (Set.finite_range differences).isSeparable
  have hFJ (z : (H).normalizer) (hz : z ∈ F) : z ∈ (H).normalizerIdeal.ideal := by
    obtain ⟨K,rfl⟩ := hz
    exact c.amplifiedCompact_mem_tensorConnectionFamilyNormalizerIdeal hunit d Q hConn K.val
      (((M).mem_compactIdeal _).mp K.property) _
  have hSJ (z : (H).normalizer) (hz : z ∈ (H).normalizerIdeal.ideal) (u : D) (hu : u ∈ S) :
      ρ z*u ∈ (T).compactIdeal := by
    have hzC : (q) (star (ρ z)) ∈ (c.tensorConnectionFamilyCalkinRightIdeal hunit d Q).submodule :=
      (((H).mem_normalizerIdeal z).mp hz).2
    rcases hu with hu|hu
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
      exact c.tensorConnectionCalkinIdeal_mul_defect hunit d (Q i) (hQ i) hP (ρ z)
        (c.mem_tensorConnectionCalkinRightIdeal_of_family hunit d Q i hzC) hi
    · obtain ⟨⟨i,j⟩,rfl⟩ := hu
      have hz' := c.tensorConnectionFamilyCalkinRightIdeal_annihilated hunit d Q i j hzC
      apply (J).quotientStarHom_eq_zero.mp
      simpa only [differences,map_mul,map_star,map_sub,star_mul,star_sub,star_star,
        (hQ i).star_eq,(hQ j).star_eq,star_zero] using congrArg star hz'
  have hSC (u : D) (hu : u ∈ S) : u ∈ (ET).normContinuousEndomorphisms := by
    rcases hu with hu|hu
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
      exact c.tensorConnectionDefects_normContinuous hunit d (Q i) (hQC i) hPC hi
    · obtain ⟨⟨i,j⟩,rfl⟩ := hu
      exact (ET).normContinuousEndomorphisms.sub_mem (hQC i) (hQC j)
  let i₀ : I := Classical.choice inferInstance
  have hAction : ∀ g z, ρ ((ξ) g z)=(ET).translate g (ρ z) := fun _ _ => rfl
  letI : SeparableSpace (ET).hilbert.V := inferInstanceAs (SeparableSpace (T).V)
  obtain ⟨n,m,hn,hm,hOne,hnC,hmC,hEq,hA,hB,hC⟩ :=
    (ET).exists_haarTechnicalPartitionOn μ (ξ) ρ hAction (H).normalizerIdeal
      (c.tensorConnectionFamilyNormalizerIdeal_invariant hunit d Q)
      F V S hF hV hS ⟨_,Set.mem_range_self (0 : (M).compactIdeal)⟩
      ⟨P₀,Or.inl (Or.inl rfl)⟩ ⟨differences (i₀,i₀),Or.inr (Set.mem_range_self _)⟩ hFJ hSJ hSC
  refine ⟨m,n,hm,hn,(add_comm _ _).trans hOne,hmC,hnC,fun g => (hEq g).symm,?_,?_,?_,
    hC P₀ (Or.inl (Or.inl rfl)),?_,?_⟩
  · intro k hk
    let k₀ : (M).compactIdeal := ⟨k,((M).mem_compactIdeal _).mpr hk⟩
    exact hA (liftCompact k₀) (Set.mem_range_self k₀)
  · intro i x hx
    exact hB x (Or.inl (Set.mem_iUnion.mpr ⟨i,hx⟩))
  · intro i j
    exact hB (differences (i,j)) (Or.inr (Set.mem_range_self (i,j)))
  · intro i
    exact hC (Q₀ i) (Or.inl (Or.inr (Set.mem_range_self i)))
  · intro a
    exact hC (π₀ a) (Or.inr (Set.mem_range_self a))

end Bost.Analytic.KasparovCycle
