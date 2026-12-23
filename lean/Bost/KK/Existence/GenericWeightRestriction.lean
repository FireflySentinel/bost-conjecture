module

public import Bost.KK.Existence.GenericWeightData
public import Bost.KK.Existence.Separable

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle


open Bost.KK.Existence Bost.KK.Uniqueness Bost.KK.RealCStar Bost.Statement
open MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G A B C C' I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  [NonUnitalCStarAlgebra C'] [PartialOrder C'] [StarOrderedRing C']
  {γ' : IsometricAction ℂ G C'}
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous]
  (d : KasparovCycle α β) (E₀ : EquivariantHilbertModule γ) (EC₀ : EquivariantHilbertModule γ') [E₀.StronglyContinuous] [d.E.StronglyContinuous]


local notation "M" => d.E.hilbert
local notation "T" => E₀.hilbert
local notation "E" => E₀
local notation "D" => HilbertModule.adjointable (T)
local notation "EC" => EC₀
local notation "DC" => HilbertModule.adjointable (EquivariantHilbertModule.hilbert (EC))
variable (amp₀ : d.E.hilbert.adjointable →⋆ₐ[𝕜] E₀.hilbert.adjointable)
local notation "amp" => amp₀
local notation "P" => (amp) d.operator
local notation "π" => fun a => (amp) (repAdj d a)
variable (H : ComplexificationData E₀ EC₀)
local notation "Cplx" => H.toComplex
local notation "Re" => H.toReal

local instance genericWeightRestriction_weightsTensorReal : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance genericWeightRestriction_weightsSourceReal : NormedAlgebra ℝ (M).adjointable := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance genericWeightRestriction_weightsTensorScalarTower : IsScalarTower ℝ 𝕜 D := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance genericWeightRestriction_weightsSourceScalarTower : IsScalarTower ℝ 𝕜 (M).adjointable := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance genericWeightRestriction_weightsComplexReal : NormedAlgebra ℝ DC := NormedAlgebra.restrictScalars ℝ ℂ _
local instance genericWeightRestriction_weightsComplexOrder : PartialOrder DC := CStarAlgebra.spectralOrder _
local instance genericWeightRestriction_weightsComplexStarOrder : StarOrderedRing DC := CStarAlgebra.spectralOrderedRing _


local notation "φ" => genericComplexAmp d E₀ EC₀ amp₀ H
variable (Q : I → E₀.hilbert.adjointable)
local notation "QC" => fun i => (Cplx) (Q i)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [PartialOrder C'] [StarOrderedRing C'] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [E₀.StronglyContinuous] [d.E.StronglyContinuous] in
theorem restrict_genericFamilyWeights (mC nC : DC) (hm : (0 : DC) ≤ mC) (hn : (0 : DC) ≤ nC) (hSum : mC+nC=1)
    (hmC : Continuous fun g : G => (EC).translate g mC)
    (hnC : Continuous fun g : G => (EC).translate g nC)
    (hEq : ∀ g, (EC).translate g mC-mC ∈ (EC).hilbert.compactIdeal ∧
      (EC).translate g nC-nC ∈ (EC).hilbert.compactIdeal)
    (hA : ∀ a : (M).adjointable, a.val ∈ (M).compactOperators → mC*(φ) a ∈ (EC).hilbert.compactIdeal)
    (hB : ∀ z ∈ (Cplx) '' genericConnectionDefectSet d E₀ amp₀ Q, nC*z ∈ (EC).hilbert.compactIdeal)
    (hV' : ∀ a ∈ ({d.operator} : Set (M).adjointable) ∪ Set.range (repAdj d),
      nC*(φ) a-(φ) a*nC ∈ (EC).hilbert.compactIdeal)
    (hQ' : ∀ i, nC*(QC) i-(QC) i*nC ∈ (EC).hilbert.compactIdeal) :
    ∃ m n : D, IsPos m ∧ IsPos n ∧ m+n=1 ∧
      Continuous (fun g : G => (E).translate g m) ∧ Continuous (fun g : G => (E).translate g n) ∧
      (∀ g, ((E).translate g m-m).val ∈ (T).compactOperators ∧ ((E).translate g n-n).val ∈ (T).compactOperators) ∧
      (∀ S : (M).adjointable, S.val ∈ (M).compactOperators → (m*(amp) S).val ∈ (T).compactOperators) ∧
      (∀ z ∈ genericConnectionDefectSet d E₀ amp₀ Q, (n*z).val ∈ (T).compactOperators) ∧
      (n*P-P*n).val ∈ (T).compactOperators ∧
      (∀ i, (n*Q i-Q i*n).val ∈ (T).compactOperators) ∧
      (∀ a : A, (n*(π) a-(π) a*n).val ∈ (T).compactOperators) := by
  let m := (Re) mC
  let n := (Re) nC
  have he : m+n=1 := (H.real_add mC nC).symm.trans ((congrArg (Re) hSum).trans (H.real_one))
  have hmCont : Continuous fun g : G => (E).translate g m :=
    ((H.continuous_real).comp hmC).congr (fun g => H.real_translate g mC)
  have hnCont : Continuous fun g : G => (E).translate g n :=
    ((H.continuous_real).comp hnC).congr (fun g => H.real_translate g nC)
  have hK (T' : DC) (hT : T' ∈ ((EC).hilbert).compactIdeal) :=
    H.real_compact T' ((((EC).hilbert).mem_compactIdeal _).mp hT)
  refine ⟨m,n,H.real_pos mC hm,H.real_pos nC hn,he,hmCont,hnCont,?_,?_,?_,?_,?_,?_⟩
  · intro g
    have hh (T' : DC) (hT : (EC).translate g T'-T' ∈ ((EC).hilbert).compactIdeal) :
        ((E).translate g ((Re) T')-(Re) T').val ∈ (T).compactOperators := by
      have h := hK _ hT
      rw [H.real_sub,H.real_translate] at h
      exact h
    exact ⟨hh _ (hEq g).1,hh _ (hEq g).2⟩
  · intro a ha
    have h := hK _ (hA a ha)
    change ((Re) (mC*(Cplx) ((amp) a))).val ∈ (T).compactOperators at h
    exact (congrArg Subtype.val (H.real_mul_right mC ((amp) a))) ▸ h
  · intro z hz
    have h := hK _ (hB ((Cplx) z) ⟨z,hz,rfl⟩)
    exact (congrArg Subtype.val (H.real_mul_right nC z)) ▸ h
  · have h := hK _ (hV' d.operator (Or.inl rfl))
    change ((Re) (nC*(Cplx) P-(Cplx) P*nC)).val ∈ (T).compactOperators at h
    rw [H.real_sub,H.real_mul_right,H.real_mul_left] at h
    exact h
  · intro i
    have h := hK _ (hQ' i)
    change ((Re) (nC*(Cplx) (Q i)-(Cplx) (Q i)*nC)).val ∈ (T).compactOperators at h
    rw [H.real_sub,H.real_mul_right,H.real_mul_left] at h
    exact h
  · intro a
    have h := hK _ (hV' (repAdj d a) (Or.inr (Set.mem_range_self a)))
    change ((Re) (nC*(Cplx) ((π) a)-(Cplx) ((π) a)*nC)).val ∈ (T).compactOperators at h
    rw [H.real_sub,H.real_mul_right,H.real_mul_left] at h
    exact h
end Bost.Analytic.KasparovCycle
