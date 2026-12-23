module

public import Bost.KK.Graded.ProductExistence
public import Bost.KK.Graded.ProductWeights
public import Bost.KK.Graded.ProductBridgeQuotient

@[expose] public noncomputable section

namespace Bost.Analytic.GradedKasparovCycle

open Bost.KK.Graded Bost.KK.Existence Bost.KK.RealCStar Bost.Statement MeasureTheory MeasureTheory.Measure TopologicalSpace

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
  [β.PreservesStar] [γ.PreservesStar]
  (d : GradedKasparovCycle (CoefficientGrading.trivial α) κB)
  (c : GradedKasparovCycle κB κC)

local notation "Md" => d.E.hilbert
local notation "H" => c.correspondence.tensorHilbert d.E.hilbert
local notation "E" => c.correspondence.tensorEquivariant d.E
local notation "L" => HilbertModule.adjointable (H)
local notation "J" => HilbertModule.compactClosedStarIdeal (H)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "Γ" => GradedModuleData.gradeConjHom (d.tensorModuleGrading c)
local notation "Γq" => GradedModuleData.calkinGrade (d.tensorModuleGrading c)
local notation "amp" => c.correspondence.tensorAmpHom (Md)
local notation "P" => amp d.operator
local notation "π" => fun a : A => amp (d.correspondence.repAdj a)

local instance partitionOrder : PartialOrder L := CStarAlgebra.spectralOrder _
local instance partitionStarOrder : StarOrderedRing L := CStarAlgebra.spectralOrderedRing _

local instance partitionRealL : NormedAlgebra ℝ L := NormedAlgebra.restrictScalars ℝ ℂ _
local instance partitionRealR : NormedAlgebra ℝ (J).Quotient :=
  NormedAlgebra.restrictScalars ℝ ℂ _
local instance partitionTowerL : IsScalarTower ℝ ℂ L :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance partitionTowerR : IsScalarTower ℝ ℂ (J).Quotient :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

variable {I : Type*} (Q : I → (HilbertModule.adjointable (c.correspondence.tensorHilbert d.E.hilbert)))

theorem gradedBridgePositive_of_partition (i₀ i : I) (n : L)
    (w : gradedProductPartition d c (Q i₀)) (hwN : w.n=evenPart (Γ) n)
    (hP : IsSelfAdjoint (P)) (hQ : ∀ i, IsSelfAdjoint (Q i))
    (hOdd : ∀ i, (Γ) (Q i)=-Q i)
    (hN : n*Q i-Q i*n ∈ (H).compactIdeal)
    (hD : n*(Q i-Q i₀) ∈ (H).compactIdeal)
    (a : A)
    (hPos : 0≤(q) ((π) a*((P)*Q i+Q i*(P))*(π) (star a))) :
    0≤(q) ((π) a*(w.operator*Q i+Q i*w.operator)*(π) (star a)) := by
  have hStar : (q) ((π) (star a))=star ((q) ((π) a)) := by
    rw [← map_star,← map_star,d.correspondence.repAdj_star]
  exact bridgePartition_positive w (Q i) a ((π) (star a)) hP (hQ i₀) (hQ i)
    (gradedBridge_commute d c Q i₀ i n w hwN hOdd hN)
    (gradedBridge_annihilate d c Q i₀ i n w hwN hOdd hD) hStar hPos

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C]

variable [SeparableSpace A] [SeparableSpace d.E.hilbert.V] [SeparableSpace (c.correspondence.tensorHilbert d.E.hilbert).V]
    [Finite I] (i₀ : I) (μ : Measure G) [IsHaarMeasure μ]

include μ in
theorem exists_gradedProductBridge
    (hd : star d.operator=d.operator) (hc : star c.operator=c.operator)
    (hP : Continuous fun g : G => d.E.translate g d.operator)
    (hQ : ∀ i, star (Q i)=Q i) (hQC : ∀ i, Continuous fun g : G => (E).translate g (Q i))
    (hConn : ∀ i, c.GeneralTensorConnection d (Q i)) (hOdd : ∀ i, (Γ) (Q i)=-Q i)
    (hPos : ∀ i a, 0≤(q) ((π) a*((P)*Q i+Q i*(P))*(π) (star a))) :
    ∃ w : gradedProductPartition d c (Q i₀),
      Continuous (fun g : G => (E).translate g w.operator) ∧
      ∀ i a, 0≤(q) ((π) a*(w.operator*Q i+Q i*w.operator)*(π) (star a)) := by
  let : Nonempty I := ⟨i₀⟩
  obtain ⟨m,n,hm,hn,hOne,hmC,hnC,hEq,hA,hB,hD,hCP,hCQ,hCπ⟩ :=
    exists_gradedFamilyProductWeights d c μ Q hd hc hP hQ hQC hConn
  obtain ⟨w,hwN,hwMC,hwNC⟩ := gradedProductPartitionOfWeights d c (Q i₀) m n (hOdd i₀) hm hn hOne
    hmC hnC hEq hA (hB i₀) hCP (hCQ i₀) hCπ
  have hPC : Continuous fun g : G => (E).translate g (P) := productAmp_orbit d c d.operator hP
  have hPs : IsSelfAdjoint (P) := (show IsSelfAdjoint d.operator from hd).map (amp)
  refine ⟨w,w.continuous_operator_orbit (E).conjugationStarAlgHom hwMC hwNC hPC (hQC i₀),fun i a => ?_⟩
  exact gradedBridgePositive_of_partition d c Q i₀ i n w hwN hPs hQ hOdd (hCQ i) (hD i i₀) a (hPos i a)

end Bost.Analytic.GradedKasparovCycle
