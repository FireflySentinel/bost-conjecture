module

public import Bost.KK.Existence.CanonicalProductCore
public import Bost.KK.Existence.TensorPartition
public import Bost.KK.Existence.TensorWeights
public import Bost.KK.Existence.Separable
public import Bost.KK.Existence.TensorAveraging
public import Bost.KK.Existence.TensorGradedConnection
public import Bost.KK.Existence.TensorConnectionTransfer
public import Bost.KK.Existence.TensorConnectionSelection
public import Bost.KK.Relations

@[expose] public noncomputable section

namespace Bost.KK.Existence


open Bost.Analytic Bost.Analytic.KasparovCycle Bost.KK.Uniqueness Bost.Statement
open MeasureTheory MeasureTheory.Measure TopologicalSpace

universe w

variable {𝕜 : Type} [RCLike 𝕜] {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  [SeparableSpace A] [SeparableSpace B] [SeparableSpace C]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous]
  (c : ContinuousKasparovCycle.{_,_,_,_,w} β γ) (d : ContinuousKasparovCycle.{_,_,_,_,w} α β)

local notation "c₀" => c.toKasparovCycle
local notation "d₀" => d.toKasparovCycle
local notation "M" => d.E.hilbert
local notation "T" => KasparovCycle.tensorHilbert (c₀) (M)
local notation "E" => KasparovCycle.tensorEquivariant (c₀) d.E
local notation "D" => HilbertModule.adjointable (T)
local notation "amp" => KasparovCycle.tensorAmpHom (c₀) (M)
local notation "P" => (amp) d.operator
local notation "Γ" => KasparovCycle.tensorGrading (c₀) (M) d.grading d.grading_star d.grading_square
local instance tensorProductMain_productTensorReal : NormedSpace ℝ (E).hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance tensorProductMain_productTensorTower : IsScalarTower ℝ 𝕜 (E).hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance tensorProductMain_productDReal : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _


variable (μ : Measure G) [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]

include μ in
omit [β.StronglyContinuous] [γ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem exists_normContinuous_product (hc : star c.operator=c.operator) (hd : star d.operator=d.operator)
    (hC : Continuous fun g : G => c.E.translate g c.operator) (hD : Continuous fun g : G => d.E.translate g d.operator) :
    ∃ F : D, star F=F ∧ Continuous (fun g : G => (E).translate g F) ∧
      (Γ)*F=-(F*(Γ)) ∧ (c₀).GeneralTensorConnection (d₀) F ∧
      (∀ a, (F.val*(c₀).tensorRepresentation (d₀) a-(c₀).tensorRepresentation (d₀) a*F.val) ∈ (T).compactOperators) ∧
      (∀ a, ((F.val*F.val-1)*(c₀).tensorRepresentation (d₀) a) ∈ (T).compactOperators) ∧
      (∀ g a, (((E).translateMap g F.val-F.val)*(c₀).tensorRepresentation (d₀) a) ∈ (T).compactOperators) ∧
      (∀ a, ∃ k ∈ (T).compactOperators, IsPositiveOperator («M» := (T))
        ((c₀).tensorRepresentation (d₀) a*((P).val*F.val+F.val*(P).val)*(c₀).tensorRepresentation (d₀) (star a)+k)) := by
  let : SeparableSpace (M).V := (M).separableSpace_of_generalCountablyGenerated d.countablyGenerated
  let : SeparableSpace (T).V := (T).separableSpace_of_generalCountablyGenerated ((c₀).tensor_countablyGenerated (M) d.countablyGenerated)
  let : c.E.StronglyContinuous := c.continuous_module
  let : d.E.StronglyContinuous := d.continuous_module
  obtain ⟨R',hR's,hR'odd,hR'conn,hR'cont⟩ := exists_normContinuousGeneralTensorConnection c d μ hc hC
  let Q : Unit → D := fun _ => R'
  obtain ⟨m,n,hm,hn,hSum,hmC,hnC,hEq,hA,hB,hP',hQ',hπ⟩ := (c₀).exists_tensorFamilyWeights (d₀) Q μ hc
    (fun _ => hR'conn) hd hD (fun _ => hR's) (fun _ => hR'cont)
  have hPC : Continuous fun g : G => (E).translate g (P) := by
    have h : Continuous (amp) := ((c₀).tensorAmpCLM (M)).continuous.subtype_mk _
    exact (h.comp hD).congr fun g => ((c₀).tensorAmp_translate (d₀) g d.operator).symm
  have hΓ : star (Γ)=(Γ) := (c₀).tensorGrading_star (M) d.grading d.grading_star d.grading_square
  have hΓ₂ := (c₀).tensorGrading_square (M) d.grading d.grading_star d.grading_square
  obtain ⟨F,hFs,hFO,hFOdd,hFComp,hFCom,hFSq,hFEq,hFPos⟩ := canonicalNormContinuousProductCore
    (d₀) (E) (amp) (Γ) Q ((c₀).tensorAmp_translate (d₀)) hΓ hΓ₂ ((c₀).tensorGrading_equivariant (d₀))
    ((c₀).tensorGrading_amp_shift (d₀)) ((c₀).tensorAmp_first_odd (d₀))
    (fun a => Subtype.ext ((c₀).tensorRepresentation_even (d₀) a)) () hd hPC (fun _ => hR's) (fun _ => hR'cont) (fun _ => hR'odd)
    m n hm hn hSum hmC hnC hEq hA hB hP' hQ' hπ
  have hFC := (c₀).generalTensorConnection_of_compact_difference (d₀) F R' hR'conn hFComp
  exact ⟨F,hFs,hFO,hFOdd,hFC,hFCom,hFSq,hFEq,hFPos⟩

end Bost.KK.Existence

