module

public import Bost.KK.Existence.CanonicalWeights
public import Bost.KK.Existence.TensorConnectionEquivariance
public import Bost.KK.Existence.TensorDefectSet
public import Bost.KK.Existence.TensorWeightInputs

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
variable [Finite I] [Nonempty I] [SeparableSpace A] [SeparableSpace d.E.hilbert.V] [SeparableSpace (c.tensorHilbert d.E.hilbert).V]
  (μ : Measure G) [IsHaarMeasure μ]

include μ in
omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem exists_tensorFamilyWeights (hc : star c.operator=c.operator) (hConn : ∀ i, c.GeneralTensorConnection d (Q i))
    (hP : star d.operator=d.operator) (hPC : Continuous fun g : G => d.E.translate g d.operator)
    (hQ : ∀ i, star (Q i)=Q i) (hQC : ∀ i, Continuous fun g : G => (E).translate g (Q i)) :
    ∃ m n : D, IsPos m ∧ IsPos n ∧ m+n=1 ∧
      Continuous (fun g : G => (E).translate g m) ∧ Continuous (fun g : G => (E).translate g n) ∧
      (∀ g, ((E).translate g m-m).val ∈ (T).compactOperators ∧ ((E).translate g n-n).val ∈ (T).compactOperators) ∧
      (∀ S : (M).adjointable, S.val ∈ (M).compactOperators → (m*(amp) S).val ∈ (T).compactOperators) ∧
      (∀ z ∈ c.tensorConnectionDefectSet d Q, (n*z).val ∈ (T).compactOperators) ∧
      (n*P-P*n).val ∈ (T).compactOperators ∧
      (∀ i, (n*Q i-Q i*n).val ∈ (T).compactOperators) ∧
      (∀ a : A, (n*(π) a-(π) a*n).val ∈ (T).compactOperators) := by
  let : (E).StronglyContinuous := c.tensorEquivariant_stronglyContinuous d.E
  have haC : Continuous (amp) := (c.tensorAmpCLM (M)).continuous.subtype_mk _
  have ha (g : G) (S : (M).adjointable) :
      (E).translate g ((amp) S)=(amp) (d.E.translate g S) := c.tensorAmp_translate d g S
  have hDef := c.tensorFamilyConnectionDefects d Q hc hConn
  exact exists_canonicalFamilyWeights d (E) (amp) Q μ haC ha hDef.1 hDef.2.1 hDef.2.2 hP hPC hQ hQC

end Bost.Analytic.KasparovCycle
