module

public import Bost.KK.Existence.GenericWeights
public import Bost.KK.Existence.CanonicalComplexificationSeparable

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle


open Bost.KK.Existence Bost.KK.Uniqueness Bost.KK.RealCStar Bost.Statement
open MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G A B C I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous]
  (d : KasparovCycle α β) (E₀ : EquivariantHilbertModule γ) [E₀.StronglyContinuous] [d.E.StronglyContinuous]



local instance canonicalWeightsCoeffReal : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 _
local instance canonicalWeightsCoeffTower : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance canonicalWeightsCoeffStar : StarModule ℝ C := starModule_real (𝕜 := 𝕜)
local instance canonicalWeightsCoeffScalarTower : IsScalarTower ℝ C C := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance canonicalWeightsCoeffComm : SMulCommClass ℝ C C := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance canonicalWeightsCoeffCStar : Fact (IsCStar ℝ C) := ⟨isCStar_real (Fact.out : IsCStar 𝕜 C)⟩
local instance canonicalWeightsCoeffOrder : PartialOrder (Cx C) := CStarAlgebra.spectralOrder _
local instance canonicalWeightsCoeffStarOrder : StarOrderedRing (Cx C) := CStarAlgebra.spectralOrderedRing _
local notation "M" => d.E.hilbert
local notation "T" => E₀.hilbert
local notation "E" => E₀
local notation "D" => HilbertModule.adjointable (T)
local notation "EC" => complexEquivariant E₀
variable (amp₀ : d.E.hilbert.adjointable →⋆ₐ[𝕜] E₀.hilbert.adjointable)
local notation "amp" => amp₀
local notation "P" => (amp) d.operator
local notation "π" => fun a => (amp) (repAdj d a)
variable (Q : I → E₀.hilbert.adjointable)

variable [Finite I] [Nonempty I] [SeparableSpace A] [SeparableSpace d.E.hilbert.V] [SeparableSpace E₀.hilbert.V]
  (μ : Measure G) [IsHaarMeasure μ]

include μ in
omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] in
theorem exists_canonicalFamilyWeights (haC : Continuous (amp))
    (hAmpEq : ∀ (g : G) S, (E).translate g ((amp) S)=(amp) (d.E.translate g S))
    (hSquare : ∀ (g : G) (i : I) (U : (M).adjointable), U.val ∈ (M).compactOperators →
      (((E).translate g (Q i)*(E).translate g (Q i)-1)*(amp) U).val ∈ (T).compactOperators)
    (hDiff : ∀ (g h : G) (i j : I) (U : (M).adjointable), U.val ∈ (M).compactOperators →
      (((E).translate g (Q i)-(E).translate h (Q j))*(amp) U).val ∈ (T).compactOperators)
    (hComm : ∀ (g : G) (i : I) (R : (M).adjointable) (s : Bool), d.grading*R=Bost.KK.Existence.gradedSign s (R*d.grading) →
      ∀ U : (M).adjointable, U.val ∈ (M).compactOperators →
        (Bost.KK.Existence.gradedConnectionCommutator s ((E).translate g (Q i)) ((amp) R)*(amp) U).val ∈ (T).compactOperators) 
    (hP : star d.operator=d.operator) (hPC : Continuous fun g : G => d.E.translate g d.operator)
    (hQ : ∀ i, star (Q i)=Q i) (hQC : ∀ i, Continuous fun g : G => (E).translate g (Q i)) :
    ∃ m n : D, IsPos m ∧ IsPos n ∧ m+n=1 ∧
      Continuous (fun g : G => (E).translate g m) ∧ Continuous (fun g : G => (E).translate g n) ∧
      (∀ g, ((E).translate g m-m).val ∈ (T).compactOperators ∧ ((E).translate g n-n).val ∈ (T).compactOperators) ∧
      (∀ S : (M).adjointable, S.val ∈ (M).compactOperators → (m*(amp) S).val ∈ (T).compactOperators) ∧
      (∀ z ∈ genericConnectionDefectSet d E₀ amp₀ Q, (n*z).val ∈ (T).compactOperators) ∧
      (n*P-P*n).val ∈ (T).compactOperators ∧
      (∀ i, (n*Q i-Q i*n).val ∈ (T).compactOperators) ∧
      (∀ a : A, (n*(π) a-(π) a*n).val ∈ (T).compactOperators) := by
  let : (EC).StronglyContinuous := complexEquivariant_stronglyContinuous E₀
  let : SeparableSpace (EC).hilbert.V :=
    separableSpace_complexEquivariant E₀
  exact exists_genericFamilyWeights d E₀ (EC) amp₀ (canonicalComplexificationData E₀) Q μ
    haC hAmpEq hSquare hDiff hComm hP hPC hQ hQC

end Bost.Analytic.KasparovCycle
