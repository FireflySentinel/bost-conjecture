module

public import Bost.KK.Existence.ConnectionAnnihilator
public import Bost.KK.Existence.TensorConnectionEquivariance
public import Bost.KK.Existence.TensorDefectSet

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
  (c : KasparovCycle β γ) (d : KasparovCycle α β) [c.E.StronglyContinuous] [d.E.StronglyContinuous]

local notation "M" => d.E.hilbert
local notation "T" => c.tensorHilbert (M)
local notation "E" => c.tensorEquivariant d.E
local notation "D" => HilbertModule.adjointable (T)
local notation "amp" => c.tensorAmpHom (M)
local notation "P" => (amp) d.operator
local notation "π" => fun a => (amp) (repAdj d a)

variable (Q : I → (c.tensorHilbert d.E.hilbert).adjointable)
omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [c.E.StronglyContinuous] [d.E.StronglyContinuous] [CStarRing A] in
theorem tensorFamilyConnectionDefects (hc : star c.operator=c.operator) (hConn : ∀ i, c.GeneralTensorConnection d (Q i)) :
    (∀ (g : G) (i : I) (U : (M).adjointable), U.val ∈ (M).compactOperators →
      (((E).translate g (Q i)*(E).translate g (Q i)-1)*(amp) U).val ∈ (T).compactOperators) ∧
    (∀ (g h : G) (i j : I) (U : (M).adjointable), U.val ∈ (M).compactOperators →
      (((E).translate g (Q i)-(E).translate h (Q j))*(amp) U).val ∈ (T).compactOperators) ∧
    (∀ (g : G) (i : I) (R : (M).adjointable) (s : Bool), d.grading*R=Bost.KK.Existence.gradedSign s (R*d.grading) →
      ∀ U : (M).adjointable, U.val ∈ (M).compactOperators →
        (Bost.KK.Existence.gradedConnectionCommutator s ((E).translate g (Q i)) ((amp) R)*(amp) U).val ∈ (T).compactOperators) := by
  have ht (g : G) (i : I) := c.tensorConnection_translated d hc (Q i) (hConn i) g
  refine ⟨?_,?_,?_⟩
  · intro g i U hU
    exact c.tensorConnection_square_compact d ((E).translate g (Q i)) (ht g i) U hU
  · intro g h i j U hU
    exact c.tensorConnection_difference_compact d ((E).translate g (Q i)) ((E).translate h (Q j))
      (ht g i) (ht h j) U hU
  · intro g i R o hR U hU
    cases o with
    | false =>
      have h : d.grading*R=(1:𝕜) • (R*d.grading) := by simpa [Bost.KK.Existence.gradedSign] using hR
      have hh := c.tensorConnection_commutator_compact d ((E).translate g (Q i)) (ht g i) R 1 h U hU
      rw [one_smul] at hh
      simpa only [Bost.KK.Existence.gradedConnectionCommutator,Bost.KK.Existence.gradedSign,Bool.false_eq_true,ite_false] using hh
    | true =>
      have h : d.grading*R=(-1:𝕜) • (R*d.grading) := by simpa [Bost.KK.Existence.gradedSign] using hR
      have hh := c.tensorConnection_commutator_compact d ((E).translate g (Q i)) (ht g i) R (-1) h U hU
      rw [neg_one_smul] at hh
      simpa only [Bost.KK.Existence.gradedConnectionCommutator,Bost.KK.Existence.gradedSign,ite_true] using hh

end Bost.Analytic.KasparovCycle
