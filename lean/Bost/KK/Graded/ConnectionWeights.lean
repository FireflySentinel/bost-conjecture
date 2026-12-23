module

public import Bost.KK.Graded.ConnectionNormalizer
public import Bost.LocallyCompact.KasparovEquivariantSeparableSelection

@[expose] public noncomputable section

namespace Bost.KK.Graded

open Bost.Analytic MeasureTheory MeasureTheory.Measure TopologicalSpace

variable {G C D I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedRing D] [NormedAlgebra ℝ D] [StarRing D]
  {γ : IsometricAction ℂ G C} (E : EquivariantHilbertModule γ) [E.StronglyContinuous]
  (μ : Measure G) [IsHaarMeasure μ]

local notation "T" => E.hilbert
local notation "L" => HilbertModule.adjointable (T)
local notation "N" => EquivariantHilbertModule.NormContinuousEndomorphismAlgebra E
local notation "J" => HilbertModule.compactClosedStarIdeal (T)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "τ" => E.conjugationStarAlgHom
local notation "ι" => E.normContinuousEndomorphismsInclusion

local instance gradedWeightsLReal : NormedAlgebra ℝ L := NormedAlgebra.restrictScalars ℝ ℂ _
local instance gradedWeightsJReal : NormedAlgebra ℝ (J).Quotient := NormedAlgebra.restrictScalars ℝ ℂ _
local instance gradedWeightsJTower : IsScalarTower ℝ ℂ (J).Quotient := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance gradedWeightsLOrder : PartialOrder L := CStarAlgebra.spectralOrder _
local instance gradedWeightsLStarOrder : StarOrderedRing L := CStarAlgebra.spectralOrderedRing _


include μ in
theorem exists_haarFamilyWeights (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) (h : FamilyActionData E φ Γ) [Finite I] [Nonempty I] [SeparableSpace (T).V]
    (hΓ₂ : Function.Involutive Γ) (hQ : ∀ i, IsSelfAdjoint (Q i)) (hQC : ∀ i, Q i ∈ E.normContinuousEndomorphisms)
    (hφC : Continuous φ) (F V : Set D) (S : Set L)
    (hF : IsSeparable F) (hV : IsSeparable V) (hS : IsSeparable S)
    (hFn : F.Nonempty) (hSn : S.Nonempty)
    (hFC : ∀ a ∈ F, φ a ∈ E.normContinuousEndomorphisms)
    (hVC : ∀ a ∈ V, φ a ∈ E.normContinuousEndomorphisms)
    (hFI : ∀ a ∈ F, (familyConnectionMap E φ) a ∈ (familyCalkinIdeal E φ Γ Q).submodule ∧ (familyConnectionMap E φ) (star a) ∈ (familyCalkinIdeal E φ Γ Q).submodule)
    (hSI : ∀ z ∈ S, ∀ x ∈ (familyCalkinIdeal E φ Γ Q).submodule, (q) (star z)*x=0)
    (hSC : ∀ z ∈ S, z ∈ E.normContinuousEndomorphisms) :
    ∃ m n : L, 0 ≤ m ∧ 0 ≤ n ∧ m+n=1 ∧
      Continuous (fun g : G => E.translate g m) ∧ Continuous (fun g : G => E.translate g n) ∧
      (∀ g, E.translate g m-m ∈ (T).compactIdeal ∧ E.translate g n-n ∈ (T).compactIdeal) ∧
      (∀ a ∈ F, m*φ a ∈ (T).compactIdeal) ∧ (∀ z ∈ S, n*z ∈ (T).compactIdeal) ∧
      (∀ a ∈ V, n*φ a-φ a*n ∈ (T).compactIdeal) ∧ (∀ i, n*Q i-Q i*n ∈ (T).compactIdeal) := by
  let : PartialOrder (familyRightIdeal E φ Γ Q).normalizer := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (familyRightIdeal E φ Γ Q).normalizer := CStarAlgebra.spectralOrderedRing _
  let lift (a : D) (ha : φ a ∈ E.normContinuousEndomorphisms) : (familyRightIdeal E φ Γ Q).normalizer :=
    ⟨E.mkNormContinuousEndomorphism (φ a) ha,familyNormalizer_amplified E φ Γ Q a ha⟩
  let liftF (a : F) := lift a.val (hFC _ a.property)
  let liftV (a : V) := lift a.val (hVC _ a.property)
  let liftQ (i : I) : (familyRightIdeal E φ Γ Q).normalizer := ⟨E.mkNormContinuousEndomorphism (Q i) (hQC i),
    familyNormalizer_connection E φ Γ Q hΓ₂ i (hQ i) (hQC i)⟩
  let F' := Set.range liftF
  let V' := Set.range liftV ∪ Set.range liftQ
  have hF' : IsSeparable F' := by
    let : SeparableSpace F := hF.separableSpace
    exact isSeparable_range (((hφC.comp continuous_subtype_val).subtype_mk _).subtype_mk _)
  have hV' : IsSeparable V' := by
    let : SeparableSpace V := hV.separableSpace
    exact (isSeparable_range (((hφC.comp continuous_subtype_val).subtype_mk _).subtype_mk _)).union (Set.finite_range liftQ).isSeparable
  have hFJ (x : (familyRightIdeal E φ Γ Q).normalizer) (hx : x ∈ F') : x ∈ (familyRightIdeal E φ Γ Q).normalizerIdeal.ideal := by
    obtain ⟨a,rfl⟩ := hx
    rw [(familyRightIdeal E φ Γ Q).mem_normalizerIdeal]
    exact ⟨(hFI a.val a.property).1,by
      change (q) (star (φ a.val)) ∈ (familyCalkinIdeal E φ Γ Q).submodule
      rw [← map_star]
      exact (hFI a.val a.property).2⟩
  have hSJ (x : (familyRightIdeal E φ Γ Q).normalizer) (hx : x ∈ (familyRightIdeal E φ Γ Q).normalizerIdeal.ideal) (z : L) (hz : z ∈ S) : (familyNormalizerInclusion E φ Γ Q) x*z ∈ (T).compactIdeal := by
    have hx' : (q) (star ((familyNormalizerInclusion E φ Γ Q) x)) ∈ (familyCalkinIdeal E φ Γ Q).submodule := (((familyRightIdeal E φ Γ Q).mem_normalizerIdeal x).mp hx).2
    apply (J).quotientStarHom_eq_zero.mp
    simpa only [map_mul,map_star,star_mul,star_star,star_zero] using congrArg star (hSI z hz _ hx')
  let i₀ : I := Classical.choice inferInstance
  obtain ⟨f,hf⟩ := hFn
  obtain ⟨n,m,hn,hm,hOne,hnC,hmC,hEq,hA,hB,hC⟩ := E.exists_haarTechnicalPartitionOn μ (familyNormalizerAction E φ Γ Q h) (familyNormalizerInclusion E φ Γ Q)
    (fun g x => rfl) (familyRightIdeal E φ Γ Q).normalizerIdeal (familyNormalizerIdeal_invariant E φ Γ Q h)
    F' V' S hF' hV' hS ⟨_,Set.mem_range_self (⟨f,hf⟩ : F)⟩ ⟨_,Or.inr (Set.mem_range_self i₀)⟩ hSn
    hFJ hSJ hSC
  refine ⟨m,n,hm,hn,(add_comm _ _).trans hOne,hmC,hnC,fun g => (hEq g).symm,?_,hB,?_,?_⟩
  · intro a ha; exact hA (liftF ⟨a,ha⟩) (Set.mem_range_self (⟨a,ha⟩ : F))
  · intro a ha; exact hC (liftV ⟨a,ha⟩) (Or.inl (Set.mem_range_self (⟨a,ha⟩ : V)))
  · intro i; exact hC (liftQ i) (Or.inr (Set.mem_range_self i))

end Bost.KK.Graded
