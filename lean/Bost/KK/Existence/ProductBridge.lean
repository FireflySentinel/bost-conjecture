module

public import Bost.KK.Existence.TensorBridge
public import Bost.KK.Existence.TensorCarrier
public import Bost.KK.Existence.BridgePerturbation
public import Bost.KK.Existence.TensorOddCompact
public import Bost.KK.Existence.TensorAveraging
public import Bost.KK.Existence.Smoothing

@[expose] public noncomputable section

namespace Bost.KK.Existence

open Bost.Analytic Bost.Analytic.KasparovCycle Bost.KK.Uniqueness Bost.Statement Bost.KK.RealCStar
open MeasureTheory MeasureTheory.Measure TopologicalSpace


universe w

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
  (e : ContinuousKasparovCycle.{_,_,_,_,w} α γ)


local instance productBridgeCoeffRealB : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 _
local instance productBridgeCoeffTowerB : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance productBridgeCoeffRealC : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 _
local instance productBridgeCoeffTowerC : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local instance productBridgeRealC : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance productBridgeTowerC : IsScalarTower ℝ 𝕜 c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance productBridgeRealD : NormedSpace ℝ d.E.hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance productBridgeTowerD : IsScalarTower ℝ 𝕜 d.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)


local instance productBridgeRealE : NormedSpace ℝ e.E.hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance productBridgeTowerE : IsScalarTower ℝ 𝕜 e.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance productBridgeCoeffStar : StarModule ℝ C := starModule_real (𝕜 := 𝕜)
local instance productBridgeCoeffScalarTower : IsScalarTower ℝ C C := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance productBridgeCoeffComm : SMulCommClass ℝ C C := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance productBridgeCoeffIsCStar : Fact (IsCStar ℝ C) := ⟨isCStar_real (Fact.out : IsCStar 𝕜 C)⟩
local instance productBridgeCoeffCOrder : PartialOrder (Cx C) := CStarAlgebra.spectralOrder _
local instance productBridgeCoeffCStarOrder : StarOrderedRing (Cx C) := CStarAlgebra.spectralOrderedRing _

local instance productBridgeContinuousC : c.E.StronglyContinuous := c.continuous_module
local instance productBridgeContinuousD : d.E.StronglyContinuous := d.continuous_module
local instance productBridgeContinuousE : e.E.StronglyContinuous := e.continuous_module
local instance productBridgeSeparableC : SeparableSpace c.E.hilbert.V :=
  c.E.hilbert.separableSpace_of_generalCountablyGenerated c.countablyGenerated
local instance productBridgeSeparableD : SeparableSpace d.E.hilbert.V :=
  d.E.hilbert.separableSpace_of_generalCountablyGenerated d.countablyGenerated
local instance productBridgeSeparableE : SeparableSpace e.E.hilbert.V :=
  e.E.hilbert.separableSpace_of_generalCountablyGenerated e.countablyGenerated

local notation "c₀" => ContinuousKasparovCycle.toKasparovCycle c
local notation "d₀" => ContinuousKasparovCycle.toKasparovCycle d
local notation "e₀" => ContinuousKasparovCycle.toKasparovCycle e
local notation "T" => KasparovCycle.tensorHilbert (c₀) d.E.hilbert
local notation "ET" => KasparovCycle.tensorEquivariant (c₀) d.E
local notation "X" => KasparovCycle.generalTensorCreation (c₀) d.E.hilbert
local notation "Γ" => KasparovCycle.tensorGrading (c₀) d.E.hilbert d.grading d.grading_star d.grading_square
local notation "π" => KasparovCycle.tensorRepresentation (c₀) (d₀)
local notation "amp" => KasparovCycle.tensorAmpHom (c₀) d.E.hilbert

local instance productBridgeRealT : NormedSpace ℝ (T).V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance productBridgeTowerT : IsScalarTower ℝ 𝕜 (T).V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

section Averaging

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
  (b : Lp ℝ 1 μ) (hb : (∫ g, b g ∂μ)=1) (hc : star c.operator=c.operator) (hd : star d.operator=d.operator)

local notation "cS" => ContinuousKasparovCycle.generalSmoothedContinuousCycle c μ hc b hb
local notation "dS" => ContinuousKasparovCycle.generalSmoothedContinuousCycle d μ hd b hb
set_option quotPrecheck false in
local notation "cSOp" => @id c.E.hilbert.adjointable (cS).operator

omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [SeparableSpace B] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] in
theorem productBridge_creation_compact (x : d.E.hilbert.V) :
    (X x).comp ((cSOp).val-c.operator.val) ∈ c.E.hilbert.mixedCompactOperators (T) := by
  apply (c₀).generalTensorCreation_comp_localCompact d.E.hilbert d.countablyGenerated
  exact (c₀).generalAverage_left_compact μ hc b hb

omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] in
theorem productBridge_smoothed_connection (Q₀ : (T).adjointable) (hConn₀ : (c₀).GeneralTensorConnection (d₀) Q₀) :
    (cS).toKasparovCycle.GeneralTensorConnection (dS).toKasparovCycle Q₀ := by
  intro x
  let J := X (d.grading.val x)
  change Q₀.val.comp (X x)-J.comp (cSOp).val ∈ _
  have heq : Q₀.val.comp (X x)-J.comp (cSOp).val =
      Q₀.val.comp (X x)-J.comp c.operator.val-J.comp ((cSOp).val-c.operator.val) := by
    rw [ContinuousLinearMap.comp_sub]
    abel
  rw [heq]
  exact (c.E.hilbert.mixedCompactOperators (T)).sub_mem (hConn₀ x)
    (productBridge_creation_compact c d μ b hb hc _)

omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] in
theorem productBridge_average_smoothed (Q₀ : (T).adjointable) (hConn₀ : (c₀).GeneralTensorConnection (d₀) Q₀) :
    (cS).toKasparovCycle.GeneralTensorConnection (dS).toKasparovCycle ((ET).averageAdjointableL1 μ Q₀ b) := by
  let : (cS).E.StronglyContinuous := (cS).continuous_module
  let : (dS).E.StronglyContinuous := (dS).continuous_module
  have hCs : star (cS).operator=(cS).operator := (c₀).generalAverage_selfadjoint μ hc b
  exact (cS).toKasparovCycle.averageGeneralTensorConnection_isConnection (dS).toKasparovCycle μ hCs Q₀
    (productBridge_smoothed_connection c d μ b hb hc hd Q₀ hConn₀)
    (continuous_subtype_val.comp (c.generalSmoothedContinuousCycle_orbit μ hc b hb)) b hb

omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] in
theorem productBridge_unsmoothed_connection (Q : (T).adjointable)
    (hConnS : (cS).toKasparovCycle.GeneralTensorConnection (dS).toKasparovCycle Q) :
    (c₀).GeneralTensorConnection (d₀) Q := by
  intro x
  let J := X (d.grading.val x)
  change Q.val.comp (X x)-J.comp c.operator.val ∈ _
  have heq : Q.val.comp (X x)-J.comp c.operator.val =
      Q.val.comp (X x)-J.comp (cSOp).val+J.comp ((cSOp).val-c.operator.val) := by
    rw [ContinuousLinearMap.comp_sub]
    abel
  rw [heq]
  exact (c.E.hilbert.mixedCompactOperators (T)).add_mem (hConnS x)
    (productBridge_creation_compact c d μ b hb hc _)

omit [β.StronglyContinuous] [γ.StronglyContinuous] [T2Space G] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem productBridge_normContinuous (Q : Bool → (T).adjointable) (hQS : ∀ i, star (Q i)=Q i)
    (hQO : ∀ i, Continuous fun g : G => (ET).translate g (Q i))
    (hOdd : ∀ i, (Γ)*Q i=-(Q i*(Γ)))
    (hConnS : ∀ i, (cS).toKasparovCycle.GeneralTensorConnection (dS).toKasparovCycle (Q i))
    (hPos : ∀ (i : Bool) (a : A), ∃ k ∈ (T).compactOperators, IsPositiveOperator (M := T)
      ((π) a*(((amp) (dS).operator).val*(Q i).val+(Q i).val*((amp) (dS).operator).val)*(π) (star a)+k)) :
    ∃ R : (T).adjointable, star R=R ∧ Continuous (fun g : G => (ET).translate g R) ∧
      (Γ)*R=-(R*(Γ)) ∧
      (∀ a, (R.val*(π) a-(π) a*R.val) ∈ (T).compactOperators) ∧
      (∀ a, (R.val*R.val-1)*(π) a ∈ (T).compactOperators) ∧
      (∀ g a, ((ET).translateMap g R.val-R.val)*(π) a ∈ (T).compactOperators) ∧
      (∀ i a, ∃ k ∈ (T).compactOperators, IsPositiveOperator (M := T)
        ((π) a*((Q i).val*R.val+R.val*(Q i).val)*(π) (star a)+k)) := by
  let TS := (cS).toKasparovCycle.tensorHilbert (dS).E.hilbert
  let Qs : Bool → TS.adjointable := Q
  have hPosS (i : Bool) (a : A) : ∃ k ∈ TS.compactOperators, IsPositiveOperator (M := TS)
      ((cS).toKasparovCycle.tensorRepresentation (dS).toKasparovCycle a*
        ((((cS).toKasparovCycle.tensorAmpHom (dS).E.hilbert) (dS).operator).val*(Qs i).val+
          (Qs i).val*(((cS).toKasparovCycle.tensorAmpHom (dS).E.hilbert) (dS).operator).val)*
        (cS).toKasparovCycle.tensorRepresentation (dS).toKasparovCycle (star a)+k) := hPos i a
  obtain ⟨R,hRs,hRO,hROdd,hRC,hRSq,hREq,hRPos⟩ := exists_normContinuous_bridge (cS) (dS) μ (I := Bool) false
    ((c₀).generalAverage_selfadjoint μ hc b) ((d₀).generalAverage_selfadjoint μ hd b)
    (d.generalSmoothedContinuousCycle_orbit μ hd b hb) Qs hQS hQO hOdd hConnS hPosS
  exact ⟨R,hRs,hRO,hROdd,hRC,hRSq,hREq,hRPos⟩

end Averaging

section Transport

variable (Y : d.E.hilbert.V →L[𝕜] (c.E.hilbert.V →L[𝕜] e.E.hilbert.V))
  (hY : ProductWith d.toKasparovCycle c.toKasparovCycle e.toKasparovCycle Y)

local notation "U" => KasparovCycle.tensorCarrierEquiv (c₀) (d₀) (e₀) Y hY
local notation "pull" => conjAdj (U) (KasparovCycle.tensorCarrierEquiv_inner (c₀) (d₀) (e₀) Y hY)
local notation "push" => conjAdj (LinearIsometryEquiv.symm (U))
  (KasparovCycle.tensorCarrierEquiv_inner_symm (c₀) (d₀) (e₀) Y hY)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
  (b : Lp ℝ 1 μ) (hb : (∫ g, b g ∂μ)=1) (S : e.E.hilbert.adjointable)

omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] in
theorem productBridge_average_pull :
    (ET).averageAdjointableL1 μ ((pull) S) b=(pull) (e.E.averageAdjointableL1 μ S b) :=
  ((c₀).tensorCarrierEquiv_average (d₀) (e₀) Y hY μ S b).symm

omit [LocallyCompactSpace G] [T2Space G] [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] in
theorem productBridge_average_selfAdjoint (hS : star S=S) :
    star ((ET).averageAdjointableL1 μ ((pull) S) b)=(ET).averageAdjointableL1 μ ((pull) S) b := by
  have h₀ : IsSelfAdjoint ((pull) S) := by
    change star ((pull) S)=(pull) S
    rw [star_conjAdj,hS]
  exact (c₀).averageGeneralTensorConnection_selfAdjoint (d₀) μ ((pull) S) h₀ b

omit [LocallyCompactSpace G] [T2Space G] [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] in
theorem productBridge_average_odd (hS : e.grading*S=-(S*e.grading)) :
    (Γ)*(ET).averageAdjointableL1 μ ((pull) S) b=-((ET).averageAdjointableL1 μ ((pull) S) b*(Γ)) := by
  apply (c₀).averageGeneralTensorConnection_odd (d₀) μ ((pull) S) _ b
  rw [show (Γ)=(pull) e.grading from (c₀).tensorCarrierEquiv_grade_pull (d₀) (e₀) Y hY,
    ← conjAdj_mul,← conjAdj_mul,← conjAdj_neg,hS]

omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] in
theorem productBridge_average_connection (hc : star c.operator=c.operator) (hd : star d.operator=d.operator)
    (hS : ∀ x, (Y x).comp c.operator.val-S.val.comp (Y (d.grading.val x)) ∈
      c.E.hilbert.mixedCompactOperators e.E.hilbert) :
    (ContinuousKasparovCycle.generalSmoothedContinuousCycle c μ hc b hb).toKasparovCycle.GeneralTensorConnection
      (ContinuousKasparovCycle.generalSmoothedContinuousCycle d μ hd b hb).toKasparovCycle
      ((ET).averageAdjointableL1 μ ((pull) S) b) :=
  productBridge_average_smoothed c d μ b hb hc hd _
    ((c₀).tensorCarrierEquiv_connection (d₀) (e₀) Y hY S hS)

omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] in
theorem productBridge_average_commutator
    (hS : ∀ a, ((e.E.averageAdjointableL1 μ S b).val*e.representation a
      -e.representation a*(e.E.averageAdjointableL1 μ S b).val) ∈ e.E.hilbert.compactOperators) (a : A) :
    (((ET).averageAdjointableL1 μ ((pull) S) b).val*(π) a-(π) a*((ET).averageAdjointableL1 μ ((pull) S) b).val) ∈
      (T).compactOperators := by
  rw [productBridge_average_pull c d e Y hY μ b S]
  exact (c₀).tensorCarrier_commutator_pull (d₀) (e₀) Y hY _ a (hS a)

omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [SeparableSpace C] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] in
theorem productBridge_positive (hc : star c.operator=c.operator) (hd : star d.operator=d.operator)
    (hS : star S=S)
    (hConn : (c₀).GeneralTensorConnection (d₀) ((ET).averageAdjointableL1 μ ((pull) S) b))
    (hCom : ∀ a, (((ET).averageAdjointableL1 μ ((pull) S) b).val*(π) a
      -(π) a*((ET).averageAdjointableL1 μ ((pull) S) b).val) ∈ (T).compactOperators)
    (hProd : ∃ P₀ : e.E.hilbert.adjointable,
      (∀ x y, P₀.val (Y x y)=Y (d.operator.val x) y) ∧
      (∀ a, PositiveModuloCompact (e₀) (repAdj (e₀) a*(P₀*S+S*P₀)*repAdj (e₀) (star a))))
    (hLocalR : ∀ a, ((e.E.averageAdjointableL1 μ S b-S)*repAdj (e₀) a).val ∈ e.E.hilbert.compactOperators)
    (hLocalL : ∀ a, (repAdj (e₀) a*(e.E.averageAdjointableL1 μ S b-S)).val ∈ e.E.hilbert.compactOperators)
    (a : A) :
    ∃ k ∈ (T).compactOperators, IsPositiveOperator (M := T)
      ((π) a*(((amp) (ContinuousKasparovCycle.generalSmoothedContinuousCycle d μ hd b hb).operator).val*
          ((ET).averageAdjointableL1 μ ((pull) S) b).val+
        ((ET).averageAdjointableL1 μ ((pull) S) b).val*
          ((amp) (ContinuousKasparovCycle.generalSmoothedContinuousCycle d μ hd b hb).operator).val)*
        (π) (star a)+k) := by
  let dS := ContinuousKasparovCycle.generalSmoothedContinuousCycle d μ hd b hb
  let dSOp : d.E.hilbert.adjointable := dS.operator
  let LS := e.E.averageAdjointableL1 μ S b
  have hQS := productBridge_average_selfAdjoint c d e Y hY μ b S hS
  have hQ := productBridge_average_pull c d e Y hY μ b S
  obtain ⟨P₀,hP₀,hPH⟩ := hProd
  have hA : (pull) P₀=(amp) d.operator := (c₀).tensorCarrierEquiv_amp (d₀) (e₀) Y hY P₀ hP₀
  have hPH' : PositiveModuloCompact (e₀) (repAdj (e₀) a*(P₀*LS+LS*P₀)*repAdj (e₀) (star a)) := by
    apply localizedAnticommutator_perturb (e₀) a (hPH a)
    · change e.representation a*(S.val-LS.val) ∈ _
      rw [← neg_sub,mul_neg]
      exact e.E.hilbert.compactOperators.neg_mem (hLocalL a)
    · change (S.val-LS.val)*e.representation (star a) ∈ _
      rw [← neg_sub,neg_mul]
      exact e.E.hilbert.compactOperators.neg_mem (hLocalR (star a))
  have h := (c₀).tensorCarrier_positive_pull (d₀) (e₀) Y hY P₀ LS a hPH'
  have h' : ∃ k ∈ (T).compactOperators, IsPositiveOperator (M := T)
      ((π) a*(((amp) d.operator).val*((ET).averageAdjointableL1 μ ((pull) S) b).val+
        ((ET).averageAdjointableL1 μ ((pull) S) b).val*((amp) d.operator).val)*(π) (star a)+k) := by
    change ∃ k ∈ (T).compactOperators, IsPositiveOperator (M := T)
      ((π) a*(((pull) P₀).val*((pull) LS).val+((pull) LS).val*((pull) P₀).val)*(π) (star a)+k) at h
    rwa [hA,← hQ] at h
  have hD : d.grading*(d.operator-dSOp)=-((d.operator-dSOp)*d.grading) := by
    apply Subtype.ext
    have h₀ := congrArg Subtype.val d.operator_odd
    have h₁ := congrArg Subtype.val dS.operator_odd
    change d.grading.val*d.operator.val=-(d.operator.val*d.grading.val) at h₀
    change d.grading.val*dSOp.val=-(dSOp.val*d.grading.val) at h₁
    change d.grading.val*(d.operator.val-dSOp.val)=-((d.operator.val-dSOp.val)*d.grading.val)
    rw [mul_sub,sub_mul,h₀,h₁]
    abel
  apply (c₀).tensorLocalizedAnticommutator_perturb (d₀) hc _ hQS hConn hCom d.operator dSOp hD _ a h'
  intro u
  change (d.operator.val-dSOp.val)*d.representation u ∈ _
  rw [← neg_sub,neg_mul]
  exact d.E.hilbert.compactOperators.neg_mem ((d₀).generalAverage_right_compact μ b hb u)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [MeasurableSpace G] [BorelSpace G] in
theorem productBridge_push_admissible (R : (T).adjointable) (hRs : star R=R) (hROdd : (Γ)*R=-(R*(Γ)))
    (hRC : ∀ a, (R.val*(π) a-(π) a*R.val) ∈ (T).compactOperators)
    (hRSq : ∀ a, (R.val*R.val-1)*(π) a ∈ (T).compactOperators)
    (hREq : ∀ g a, ((ET).translateMap g R.val-R.val)*(π) a ∈ (T).compactOperators) :
    (e₀).admissibleOperator ((push) R) :=
  (c₀).tensorCarrier_admissible_push (d₀) (e₀) Y hY R hRs hROdd hRC hRSq hREq

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [MeasurableSpace G] [BorelSpace G] in
theorem productBridge_push_continuous (R : (T).adjointable)
    (hRO : Continuous fun g : G => (ET).translate g R) (a : A) :
    Continuous fun g : G => (e.E.translateMap g ((push) R).val-((push) R).val)*e.representation a := by
  have hh : Continuous fun g : G => conjL (LinearIsometryEquiv.symm (U)) ((ET).translateMap g R.val) :=
    (conjL (LinearIsometryEquiv.symm (U))).continuous.comp (continuous_subtype_val.comp hRO)
  have hh' : Continuous fun g : G => e.E.translateMap g ((push) R).val := by
    apply hh.congr
    intro g
    exact ((c₀).tensorCarrierEquiv_translate_symm (d₀) (e₀) Y hY g R.val).symm
  exact (hh'.sub continuous_const).mul continuous_const

omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] in
theorem productBridge_push_positive (R : (T).adjointable)
    (hLocalR : ∀ a, ((e.E.averageAdjointableL1 μ S b-S)*repAdj (e₀) a).val ∈ e.E.hilbert.compactOperators)
    (hLocalL : ∀ a, (repAdj (e₀) a*(e.E.averageAdjointableL1 μ S b-S)).val ∈ e.E.hilbert.compactOperators)
    (a : A) (hp : ∃ k ∈ (T).compactOperators, IsPositiveOperator (M := T)
      ((π) a*(((ET).averageAdjointableL1 μ ((pull) S) b).val*R.val+
        R.val*((ET).averageAdjointableL1 μ ((pull) S) b).val)*(π) (star a)+k)) :
    PositiveModuloCompact (e₀) (repAdj (e₀) a*((push) R*S+S*(push) R)*repAdj (e₀) (star a)) := by
  have hh : (push) ((ET).averageAdjointableL1 μ ((pull) S) b)=e.E.averageAdjointableL1 μ S b := by
    rw [productBridge_average_pull c d e Y hY μ b S]
    exact (c₀).tensorCarrier_conj_symm (d₀) (e₀) Y hY _
  rw [add_comm (((ET).averageAdjointableL1 μ ((pull) S) b).val*R.val)] at hp
  have h := (c₀).tensorCarrier_positive_push (d₀) (e₀) Y hY R
    ((ET).averageAdjointableL1 μ ((pull) S) b) a hp
  have h' : PositiveModuloCompact (e₀) (repAdj (e₀) a*((push) R*e.E.averageAdjointableL1 μ S b+
      e.E.averageAdjointableL1 μ S b*(push) R)*repAdj (e₀) (star a)) := by
    change PositiveModuloCompact (e₀) (repAdj (e₀) a*((push) R*(push) ((ET).averageAdjointableL1 μ ((pull) S) b)+
      (push) ((ET).averageAdjointableL1 μ ((pull) S) b)*(push) R)*repAdj (e₀) (star a)) at h
    rwa [hh] at h
  exact localizedAnticommutator_perturb (e₀) a h' (hLocalL a) (hLocalR (star a))

end Transport

omit [β.StronglyContinuous] [γ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem exists_generalPositiveBridge
    (Y : d.E.hilbert.V →L[𝕜] (c.E.hilbert.V →L[𝕜] e.E.hilbert.V))
    (hc : star c.operator=c.operator) (hd : star d.operator=d.operator) (he : star e.operator=e.operator)
    (hY : ProductWith d.toKasparovCycle c.toKasparovCycle e.toKasparovCycle Y)
    (F : e.toKasparovCycle.Operator) (hF : star F.val=F.val)
    (hFY : ProductWith d.toKasparovCycle c.toKasparovCycle (e.toKasparovCycle.ofOperator F) Y) :
    ∃ S : e.toKasparovCycle.Operator, ∃ _ : ∀ a, Continuous fun g : G =>
      (e.E.translateMap g S.val.val-S.val.val)*e.representation a,
      star S.val=S.val ∧
      (∀ a, ∃ k ∈ e.E.hilbert.compactOperators, IsPositiveOperator (M := e.E.hilbert)
        (e.representation a*(e.operator.val*S.val.val+S.val.val*e.operator.val)*e.representation (star a)+k)) ∧
      (∀ a, ∃ k ∈ e.E.hilbert.compactOperators, IsPositiveOperator (M := e.E.hilbert)
        (e.representation a*(F.val.val*S.val.val+S.val.val*F.val.val)*e.representation (star a)+k)) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := MeasureTheory.Measure.haar
  obtain ⟨b,hb⟩ := Bost.LocallyCompact.exists_haarAveragingWeight μ
  let ef := (e₀).ofOperator F
  let : ef.E.StronglyContinuous := e.continuous_module
  let : SeparableSpace ef.E.hilbert.V := e.E.hilbert.separableSpace_of_generalCountablyGenerated e.countablyGenerated
  let : NormedSpace ℝ ef.E.hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
  let : IsScalarTower ℝ 𝕜 ef.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let L (i : Bool) : e.E.hilbert.adjointable := if i then F.val else e.operator
  have hLS (i : Bool) : star (L i)=L i := by cases i <;> first | exact he | exact hF
  have hLodd (i : Bool) : e.grading*L i=-(L i*e.grading) := by
    cases i <;> first | exact e.operator_odd | exact F.property.1
  have hLocalR (i : Bool) (a : A) : ((e.E.averageAdjointableL1 μ (L i) b-L i)*repAdj (e₀) a).val ∈
      e.E.hilbert.compactOperators := by
    cases i
    · exact (e₀).generalAverage_right_compact μ b hb a
    · exact ef.generalAverage_right_compact μ b hb a
  have hLocalL (i : Bool) (a : A) : (repAdj (e₀) a*(e.E.averageAdjointableL1 μ (L i) b-L i)).val ∈
      e.E.hilbert.compactOperators := by
    cases i
    · exact (e₀).generalAverage_left_compact μ he b hb a
    · exact ef.generalAverage_left_compact μ hF b hb a
  have hSmoothCom (i : Bool) (a : A) : ((e.E.averageAdjointableL1 μ (L i) b).val*e.representation a
      -e.representation a*(e.E.averageAdjointableL1 μ (L i) b).val) ∈ e.E.hilbert.compactOperators := by
    cases i
    · exact ((e₀).generalSmoothedCycle μ he b hb).compact_commutator a
    · exact (ef.generalSmoothedCycle μ hF b hb).compact_commutator a
  have hConnY (i : Bool) : ∀ x, (Y x).comp c.operator.val-(L i).val.comp (Y (d.grading.val x)) ∈
      c.E.hilbert.mixedCompactOperators e.E.hilbert := by
    cases i
    · exact hY.2.2.2.2.2.1
    · exact hFY.2.2.2.2.2.1
  have hProd (i : Bool) : ∃ P₀ : e.E.hilbert.adjointable,
      (∀ x y, P₀.val (Y x y)=Y (d.operator.val x) y) ∧
      (∀ a, PositiveModuloCompact (e₀) (repAdj (e₀) a*(P₀*L i+L i*P₀)*repAdj (e₀) (star a))) := by
    cases i
    · exact hY.2.2.2.2.2.2
    · exact hFY.2.2.2.2.2.2
  let Q (i : Bool) : (T).adjointable := (ET).averageAdjointableL1 μ
    (conjAdj ((c₀).tensorCarrierEquiv (d₀) (e₀) Y hY) ((c₀).tensorCarrierEquiv_inner (d₀) (e₀) Y hY) (L i)) b
  have hConnS (i : Bool) := productBridge_average_connection c d e Y hY μ b hb (L i) hc hd (hConnY i)
  have hConn (i : Bool) : (c₀).GeneralTensorConnection (d₀) (Q i) :=
    productBridge_unsmoothed_connection c d μ b hb hc hd (Q i) (hConnS i)
  have hCom (i : Bool) := productBridge_average_commutator c d e Y hY μ b (L i) (hSmoothCom i)
  have hPos (i : Bool) (a : A) := productBridge_positive c d e Y hY μ b hb (L i) hc hd (hLS i)
    (hConn i) (hCom i) (hProd i) (hLocalR i) (hLocalL i) a
  obtain ⟨R,hRs,hRO,hROdd,hRC,hRSq,hREq,hRPos⟩ := productBridge_normContinuous c d μ b hb hc hd Q
    (fun i => productBridge_average_selfAdjoint c d e Y hY μ b (L i) (hLS i))
    (fun i => (ET).continuous_translate_averageAdjointableL1 μ _ b)
    (fun i => productBridge_average_odd c d e Y hY μ b (L i) (hLodd i)) hConnS hPos
  let R' := conjAdj (LinearIsometryEquiv.symm ((c₀).tensorCarrierEquiv (d₀) (e₀) Y hY))
    ((c₀).tensorCarrierEquiv_inner_symm (d₀) (e₀) Y hY) R
  have hR' : (e₀).admissibleOperator R' :=
    productBridge_push_admissible c d e Y hY R hRs hROdd hRC hRSq hREq
  have hR's : star R'=R' := (star_conjAdj _ _ R).trans (congrArg _ hRs)
  have hRPos' (i : Bool) (a : A) : PositiveModuloCompact (e₀) (repAdj (e₀) a*(R'*L i+L i*R')*repAdj (e₀) (star a)) :=
    productBridge_push_positive c d e Y hY μ b (L i) R (hLocalR i) (hLocalL i) a (hRPos i a)
  refine ⟨⟨R',hR'⟩,productBridge_push_continuous c d e Y hY R hRO,hR's,?_,?_⟩
  · intro a
    change PositiveModuloCompact (e₀) (repAdj (e₀) a*(e.operator*R'+R'*e.operator)*repAdj (e₀) (star a))
    have h := hRPos' false a
    change PositiveModuloCompact (e₀) (repAdj (e₀) a*(R'*e.operator+e.operator*R')*repAdj (e₀) (star a)) at h
    rwa [add_comm (R'*e.operator)] at h
  · intro a
    change PositiveModuloCompact (e₀) (repAdj (e₀) a*(F.val*R'+R'*F.val)*repAdj (e₀) (star a))
    have h := hRPos' true a
    change PositiveModuloCompact (e₀) (repAdj (e₀) a*(R'*F.val+F.val*R')*repAdj (e₀) (star a)) at h
    rwa [add_comm (R'*F.val)] at h

end Bost.KK.Existence
