module

public import Bost.KK.Existence.Separable
public import Bost.KK.Existence.TensorAveraging
public import Bost.KK.Existence.TensorGradedConnection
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
local instance tensorConnectionSelection_coeffReal : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 C
local instance tensorConnectionSelection_coeffTower : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance tensorConnectionSelection_productTensorReal : NormedSpace ℝ (E).hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance tensorConnectionSelection_productTensorTower : IsScalarTower ℝ 𝕜 (E).hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance tensorConnectionSelection_productDReal : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _


variable (μ : Measure G) [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]

include μ in
omit [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] in
theorem exists_normContinuousGeneralTensorConnection (hc : star c.operator=c.operator)
    (hC : Continuous fun g : G => c.E.translate g c.operator) :
    ∃ R : D, star R=R ∧ (Γ)*R=-(R*(Γ)) ∧ (c₀).GeneralTensorConnection (d₀) R ∧
      Continuous (fun g : G => (E).translate g R) := by
  let : SeparableSpace (M).V := (M).separableSpace_of_generalCountablyGenerated d.countablyGenerated
  let : SeparableSpace (T).V := (T).separableSpace_of_generalCountablyGenerated ((c₀).tensor_countablyGenerated (M) d.countablyGenerated)
  let : c.E.StronglyContinuous := c.continuous_module
  let : d.E.StronglyContinuous := d.continuous_module
  obtain ⟨R,hR,hOdd,hConn⟩ := (c₀).exists_tensorGradedConnection (M) c.operator hc c.compact_commutator
    c.operator_odd d.grading d.grading_star d.grading_square
  obtain ⟨w,hw⟩ := Bost.LocallyCompact.exists_haarAveragingWeight μ
  let R' : D := (E).averageAdjointableL1 μ R w
  have hR's : star R'=R' := ((c₀).averageGeneralTensorConnection_selfAdjoint (d₀) μ R hR w).star_eq
  have hR'odd : (Γ)*R'=-(R'*(Γ)) := (c₀).averageGeneralTensorConnection_odd (d₀) μ R hOdd w
  have hR'conn : (c₀).GeneralTensorConnection (d₀) R' := (c₀).averageGeneralTensorConnection_isConnection (d₀) μ hc R hConn
    (continuous_subtype_val.comp hC) w hw
  have hR'cont : Continuous fun g : G => (E).translate g R' := (E).continuous_translate_averageAdjointableL1 μ R w
  exact ⟨R',hR's,hR'odd,hR'conn,hR'cont⟩

end Bost.KK.Existence
