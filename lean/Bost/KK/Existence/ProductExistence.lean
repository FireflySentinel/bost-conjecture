module

public import Bost.KK.Existence.TensorProductMain
public import Bost.KK.Existence.TensorOddCompact
public import Bost.KK.Existence.TensorAveraging
public import Bost.KK.Existence.Smoothing

@[expose] public noncomputable section

namespace Bost.KK.Existence

open Bost.Analytic Bost.Analytic.KasparovCycle Bost.KK.Uniqueness Bost.Statement
open MeasureTheory MeasureTheory.Measure TopologicalSpace


universe w

section Smoothed

variable {𝕜 : Type} [RCLike 𝕜] {G A B C : Type*} [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

theorem smoothedOdd_difference (d₀ : KasparovCycle.{w} α β) (S : d₀.E.hilbert.adjointable)
    (hS : d₀.grading*S=-(S*d₀.grading)) :
    d₀.grading*(S-d₀.operator)=-((S-d₀.operator)*d₀.grading) := by
  have h₀ : d₀.grading*d₀.operator=-(d₀.operator*d₀.grading) := Subtype.ext (congrArg Subtype.val d₀.operator_odd)
  rw [mul_sub,sub_mul,hS,h₀]
  abel

variable [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {γ : IsometricAction 𝕜 G C}

theorem smoothedConnection_original (c₀ : KasparovCycle.{w} β γ) (d₀ : KasparovCycle.{w} α β)
    (hdC : d₀.E.hilbert.CountablyGenerated) (S : c₀.E.hilbert.adjointable)
    (hS : ∀ b, c₀.representation b*(S.val-c₀.operator.val) ∈ c₀.E.hilbert.compactOperators)
    (F : (c₀.tensorHilbert d₀.E.hilbert).adjointable)
    (h : ∀ x, F.val.comp (c₀.generalTensorCreation d₀.E.hilbert x)-
      (c₀.generalTensorCreation d₀.E.hilbert (d₀.grading.val x)).comp S.val ∈
        c₀.E.hilbert.mixedCompactOperators (c₀.tensorHilbert d₀.E.hilbert)) :
    c₀.GeneralTensorConnection d₀ F := by
  intro x
  let J := c₀.generalTensorCreation d₀.E.hilbert (d₀.grading.val x)
  have he : F.val.comp (c₀.generalTensorCreation d₀.E.hilbert x)-J.comp c₀.operator.val =
      (F.val.comp (c₀.generalTensorCreation d₀.E.hilbert x)-J.comp S.val)+J.comp (S.val-c₀.operator.val) := by
    rw [ContinuousLinearMap.comp_sub]; abel
  change F.val.comp (c₀.generalTensorCreation d₀.E.hilbert x)-J.comp c₀.operator.val ∈ _
  rw [he]
  exact (c₀.E.hilbert.mixedCompactOperators (c₀.tensorHilbert d₀.E.hilbert)).add_mem (h x)
    (c₀.generalTensorCreation_comp_localCompact d₀.E.hilbert hdC _ hS _)

theorem connection_symm (c₀ : KasparovCycle.{w} β γ) (d₀ : KasparovCycle.{w} α β)
    (F : (c₀.tensorHilbert d₀.E.hilbert).adjointable) (h : c₀.GeneralTensorConnection d₀ F) (x : d₀.E.hilbert.V) :
    (c₀.generalTensorCreation d₀.E.hilbert x).comp c₀.operator.val-
      F.val.comp (c₀.generalTensorCreation d₀.E.hilbert (d₀.grading.val x)) ∈
        c₀.E.hilbert.mixedCompactOperators (c₀.tensorHilbert d₀.E.hilbert) := by
  have hx := h (d₀.grading.val x)
  have he : d₀.grading.val (d₀.grading.val x)=x :=
    congrArg (fun S : d₀.E.hilbert.adjointable => S.val x) d₀.grading_square
  change F.val.comp (c₀.generalTensorCreation d₀.E.hilbert (d₀.grading.val x))-
    (c₀.generalTensorCreation d₀.E.hilbert (d₀.grading.val (d₀.grading.val x))).comp c₀.operator.val ∈ _ at hx
  rw [he] at hx
  have hh := (c₀.E.hilbert.mixedCompactOperators (c₀.tensorHilbert d₀.E.hilbert)).neg_mem hx
  rwa [neg_sub] at hh

end Smoothed

variable {𝕜 : Type} [RCLike 𝕜] {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  [SeparableSpace A] [SeparableSpace B] [SeparableSpace C]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous]
  (c : ContinuousKasparovCycle.{_,_,_,_,w} β γ) (d : ContinuousKasparovCycle.{_,_,_,_,w} α β)


local instance productExistenceCoeffRealB : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 _
local instance productExistenceCoeffTowerB : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance productExistenceCoeffRealC : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 _
local instance productExistenceCoeffTowerC : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local instance productExistenceRealC : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance productExistenceTowerC : IsScalarTower ℝ 𝕜 c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance productExistenceRealD : NormedSpace ℝ d.E.hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance productExistenceTowerD : IsScalarTower ℝ 𝕜 d.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)


omit [β.StronglyContinuous] [γ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem exists_generalKasparovProduct (hc : star c.operator=c.operator) (hd : star d.operator=d.operator) :
    ∃ e : ContinuousKasparovCycle.{_,_,_,_,w} α γ,
      KasparovCycle.IsKasparovProduct d.toKasparovCycle c.toKasparovCycle e.toKasparovCycle := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := MeasureTheory.Measure.haar
  let : c.E.StronglyContinuous := c.continuous_module
  let : d.E.StronglyContinuous := d.continuous_module
  obtain ⟨b,hb⟩ := Bost.LocallyCompact.exists_haarAveragingWeight μ
  let : SeparableSpace c.E.hilbert.V := c.E.hilbert.separableSpace_of_generalCountablyGenerated c.countablyGenerated
  let : SeparableSpace d.E.hilbert.V := d.E.hilbert.separableSpace_of_generalCountablyGenerated d.countablyGenerated
  let cS := c.generalSmoothedContinuousCycle μ hc b hb
  let dS := d.generalSmoothedContinuousCycle μ hd b hb
  have hCs : star cS.operator=cS.operator := c.toKasparovCycle.generalAverage_selfadjoint μ hc b
  have hDs : star dS.operator=dS.operator := d.toKasparovCycle.generalAverage_selfadjoint μ hd b
  obtain ⟨F,hF,hFC,hOdd,hConn,hCom,hSq,hEq,hPos⟩ := exists_normContinuous_product cS dS μ hCs hDs
    (c.generalSmoothedContinuousCycle_orbit μ hc b hb) (d.generalSmoothedContinuousCycle_orbit μ hd b hb)
  let T := cS.toKasparovCycle.tensorHilbert dS.E.hilbert
  let E := cS.toKasparovCycle.tensorEquivariant dS.E
  let X : d.E.hilbert.V →L[𝕜] (c.E.hilbert.V →L[𝕜] T.V) :=
    cS.toKasparovCycle.generalTensorCreation dS.E.hilbert
  let amp := cS.toKasparovCycle.tensorAmpHom dS.E.hilbert
  let Γ := cS.toKasparovCycle.tensorGrading dS.E.hilbert dS.grading dS.grading_star dS.grading_square
  let π := cS.toKasparovCycle.tensorRepresentation dS.toKasparovCycle
  let e₀ : KasparovCycle.{w} α γ := {
    E := E
    countablyGenerated := cS.toKasparovCycle.tensor_countablyGenerated _ dS.countablyGenerated
    grading := Γ
    grading_star := cS.toKasparovCycle.tensorGrading_star _ _ _ _
    grading_square := cS.toKasparovCycle.tensorGrading_square _ _ _ _
    grading_equivariant := cS.toKasparovCycle.tensorGrading_equivariant dS.toKasparovCycle
    representation := π
    representation_star := cS.toKasparovCycle.tensorRepresentation_star dS.toKasparovCycle
    representation_bound := cS.toKasparovCycle.tensorRepresentation_bound dS.toKasparovCycle
    representation_even := cS.toKasparovCycle.tensorRepresentation_even dS.toKasparovCycle
    representation_equivariant := cS.toKasparovCycle.tensorRepresentation_equivariant dS.toKasparovCycle
    operator := F
    operator_odd := hOdd
    compact_commutator := hCom
    compact_square := hSq
    compact_adjoint := fun a => by rw [hF,sub_self,zero_mul]; exact T.compactOperators.zero_mem
    compact_equivariance := hEq }
  let : cS.E.StronglyContinuous := c.continuous_module
  let : dS.E.StronglyContinuous := d.continuous_module
  let e : ContinuousKasparovCycle.{_,_,_,_,w} α γ := {
    toKasparovCycle := e₀
    continuous_domain := d.continuous_domain
    continuous_codomain := c.continuous_codomain
    continuous_module := inferInstanceAs E.StronglyContinuous
    continuous_equivariance_defect := fun a => ((continuous_subtype_val.comp hFC).sub continuous_const).mul continuous_const }
  let cSOp : c.E.hilbert.adjointable := cS.operator
  let dSOp : d.E.hilbert.adjointable := dS.operator
  have hFCn : c.toKasparovCycle.GeneralTensorConnection d.toKasparovCycle F :=
    smoothedConnection_original c.toKasparovCycle d.toKasparovCycle d.countablyGenerated cSOp
      (c.toKasparovCycle.generalAverage_left_compact μ hc b hb) F hConn
  have hPosOrig (a : A) : ∃ k ∈ T.compactOperators,
      IsPositiveOperator (M := T) (π a*((amp d.operator).val*F.val+F.val*(amp d.operator).val)*π (star a)+k) := by
    have hDiff := smoothedOdd_difference d.toKasparovCycle dSOp (Subtype.ext (congrArg Subtype.val dS.operator_odd))
    exact c.toKasparovCycle.tensorLocalizedAnticommutator_perturb d.toKasparovCycle hc F hF hFCn hCom
      dSOp d.operator hDiff (d.toKasparovCycle.generalAverage_right_compact μ b hb) a (hPos a)
  refine ⟨e,hd,hc,hF,X,?_,?_,?_,?_,?_,?_,amp d.operator,?_,hPosOrig⟩
  · exact cS.toKasparovCycle.generalTensorCreation_inner _
  · exact cS.toKasparovCycle.generalTensorCreation_dense _
  · exact cS.toKasparovCycle.tensorRepresentation_creation dS.toKasparovCycle
  · exact cS.toKasparovCycle.tensorGrading_creation _ _ _ _
  · exact cS.toKasparovCycle.tensorEquivariant_creation dS.E
  · exact connection_symm c.toKasparovCycle d.toKasparovCycle F hFCn
  · exact cS.toKasparovCycle.tensorAmpHom_creation _ _

end Bost.KK.Existence
