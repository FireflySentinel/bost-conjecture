module

public import Bost.KK.Associativity.CarrierSmoothing
public import Bost.KK.Existence.TensorOddCompact
public import Bost.KK.Existence.Smoothing
public import Bost.KK.Existence.BridgePerturbation

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Uniqueness Bost.Statement Bost.KK.Existence
  ContinuousLinearMap MeasureTheory MeasureTheory.Measure TopologicalSpace

set_option Elab.async false

variable {𝕜 : Type} [RCLike 𝕜] {G A B C : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}

section Perturb

variable {x : KasparovCycle α β} {y : KasparovCycle β γ} {z : KasparovCycle α γ}
  {T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V)}

omit [CStarRing A] [StarModule 𝕜 A] in
theorem productWith_replaceOperators (hT : ProductWith x y z T)
    (X : x.Operator) (Y : y.Operator) (Z : z.Operator)
    (hy : star y.operator=y.operator) (hZ : star Z.val=Z.val)
    (hXlocal : ∀ a, (x.operator.val-X.val.val)*x.representation a ∈ x.E.hilbert.compactOperators)
    (hYlocal : ∀ b, y.representation b*(Y.val.val-y.operator.val) ∈ y.E.hilbert.compactOperators)
    (hZleft : ∀ a, z.representation a*(z.operator.val-Z.val.val) ∈ z.E.hilbert.compactOperators)
    (hZright : ∀ a, (z.operator.val-Z.val.val)*z.representation a ∈ z.E.hilbert.compactOperators)
    (hConn : ∀ e, (T e).comp Y.val.val-Z.val.val.comp (T (x.grading.val e)) ∈
      y.E.hilbert.mixedCompactOperators z.E.hilbert) :
    ProductWith (x.ofOperator X) (y.ofOperator Y) (z.ofOperator Z) T := by
  refine ⟨hT.1,hT.2.1,hT.2.2.1,hT.2.2.2.1,hT.2.2.2.2.1,hConn,?_⟩
  obtain ⟨P,hP,hPos⟩ := hT.2.2.2.2.2.2
  let U := y.tensorCarrierEquiv x z T hT
  let hU := y.tensorCarrierEquiv_inner x z T hT
  let hUs := y.tensorCarrierEquiv_inner_symm x z T hT
  let pull := conjAdj U hU
  let push := conjAdj U.symm hUs
  let Q := pull Z.val
  let amp := y.tensorAmpHom x.E.hilbert
  let P' := ampHom hT.1 hT.2.1 X.val
  have hQConn : y.GeneralTensorConnection x Q := by
    apply y.tensorCarrierEquiv_connection x z T hT
    intro e
    have h := creation_comp_locally_compact hT.1 hT.2.1 (Y.val.val-y.operator.val) hYlocal e
    have he : (T e).comp y.operator.val-Z.val.val.comp (T (x.grading.val e)) =
        (T e).comp Y.val.val-Z.val.val.comp (T (x.grading.val e))-(T e).comp (Y.val.val-y.operator.val) := by
      rw [comp_sub]; abel
    rw [he]
    exact (y.E.hilbert.mixedCompactOperators z.E.hilbert).sub_mem (hConn e) h
  have hQs : star Q=Q := by
    change star (conjAdj U hU Z.val)=conjAdj U hU Z.val
    rw [star_conjAdj,hZ]
  have hCom (a : A) : (Q.val*y.tensorRepresentation x a-y.tensorRepresentation x a*Q.val) ∈
      (y.tensorHilbert x.E.hilbert).compactOperators :=
    y.tensorCarrier_commutator_pull x z T hT Z.val a ((z.ofOperator Z).compact_commutator a)
  have hAmp : pull P=amp x.operator := y.tensorCarrierEquiv_amp x z T hT P hP
  have hAmp' : pull P'=amp X.val := carrierEquivOfInner_amplification hT.1 hT.2.1 X.val
  have hOdd : x.grading*(x.operator-X.val)=-((x.operator-X.val)*x.grading) := by
    rw [mul_sub,sub_mul,x.operator_odd,X.property.1,neg_sub_neg,neg_sub]
  refine ⟨P',fun e η => ampHom_apply hT.1 hT.2.1 X.val e η,fun a => ?_⟩
  have hPosZ : PositiveModuloCompact z (repAdj z a*(P*Z.val+Z.val*P)*repAdj z (star a)) :=
    localizedAnticommutator_perturb z a (hPos a) (hZleft a) (hZright (star a))
  have h := y.tensorCarrier_positive_pull x z T hT P Z.val a hPosZ
  change ∃ k ∈ (y.tensorHilbert x.E.hilbert).compactOperators, KasparovCycle.IsPositiveOperator
    (M := y.tensorHilbert x.E.hilbert)
    (y.tensorRepresentation x a*((pull P).val*Q.val+Q.val*(pull P).val)*y.tensorRepresentation x (star a)+k) at h
  rw [hAmp] at h
  have h' := y.tensorLocalizedAnticommutator_perturb x hy Q hQs hQConn hCom x.operator X.val hOdd hXlocal a h
  have hh := y.tensorCarrier_positive_push x z T hT (amp X.val) Q a h'
  have hPushP : push (amp X.val)=P' := by
    rw [← hAmp']
    exact y.tensorCarrier_conj_symm x z T hT P'
  have hPushQ : push Q=Z.val := y.tensorCarrier_conj_symm x z T hT Z.val
  change ∃ k ∈ z.E.hilbert.compactOperators, KasparovCycle.IsPositiveOperator (M := z.E.hilbert)
    (z.representation a*((push (amp X.val)).val*(push Q).val+(push Q).val*(push (amp X.val)).val)*z.representation (star a)+k) at hh
  rwa [hPushP,hPushQ] at hh

end Perturb

section Smooth

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [SeparableSpace B] [SeparableSpace C]

local instance smoothRealB : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 _
local instance smoothTowerB : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance smoothRealC : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 _
local instance smoothTowerC : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

variable (μ : Measure G) [IsMulLeftInvariant μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

variable (c : ContinuousKasparovCycle α β)

local instance smoothModuleReal : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance smoothModuleTower : IsScalarTower ℝ 𝕜 c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance smoothModuleContinuous : c.E.StronglyContinuous := c.continuous_module
local instance smoothModuleSeparable : SeparableSpace c.E.hilbert.V :=
  c.E.hilbert.separableSpace_of_generalCountablyGenerated c.countablyGenerated

def smoothOperator (b : Lp ℝ 1 μ) : c.E.hilbert.adjointable :=
  c.E.averageAdjointableL1 μ c.operator b

def smoothCycle (hc : IsSA c) (b : Lp ℝ 1 μ) (hb : (∫ g, b g ∂μ)=1) : ContinuousKasparovCycle α β :=
  c.generalSmoothedContinuousCycle μ hc b hb

omit [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [Fact (IsCStar 𝕜 B)] [CStarRing A] in
theorem smoothCycle_isSA (hc : IsSA c) (b : Lp ℝ 1 μ) (hb : (∫ g, b g ∂μ)=1) : IsSA (smoothCycle μ c hc b hb) :=
  c.toKasparovCycle.generalAverage_selfadjoint μ hc b

omit [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [Fact (IsCStar 𝕜 B)] [CStarRing A] in
theorem smoothCycle_orbit (hc : IsSA c) (b : Lp ℝ 1 μ) (hb : (∫ g, b g ∂μ)=1) :
    Continuous fun g : G => c.E.translate g (smoothCycle μ c hc b hb).operator :=
  c.generalSmoothedContinuousCycle_orbit μ hc b hb

variable {x : ContinuousKasparovCycle α β} {y : ContinuousKasparovCycle β γ} {z : ContinuousKasparovCycle α γ}
  {T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V)}

local instance smoothXReal : NormedSpace ℝ x.E.hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance smoothXTower : IsScalarTower ℝ 𝕜 x.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance smoothYReal : NormedSpace ℝ y.E.hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance smoothYTower : IsScalarTower ℝ 𝕜 y.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance smoothZReal : NormedSpace ℝ z.E.hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance smoothZTower : IsScalarTower ℝ 𝕜 z.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance smoothXCont : x.toKasparovCycle.E.StronglyContinuous := x.continuous_module
local instance smoothYCont : y.toKasparovCycle.E.StronglyContinuous := y.continuous_module
local instance smoothZCont : z.toKasparovCycle.E.StronglyContinuous := z.continuous_module
local instance smoothXSep : SeparableSpace x.E.hilbert.V := x.E.hilbert.separableSpace_of_generalCountablyGenerated x.countablyGenerated
local instance smoothYSep : SeparableSpace y.E.hilbert.V := y.E.hilbert.separableSpace_of_generalCountablyGenerated y.countablyGenerated
local instance smoothZSep : SeparableSpace z.E.hilbert.V := z.E.hilbert.separableSpace_of_generalCountablyGenerated z.countablyGenerated

omit [SeparableSpace B] [CStarRing A] [StarModule 𝕜 A] in
theorem connection_smoothed (hy : IsSA y) (hz : IsSA z) (b : Lp ℝ 1 μ) (hb : (∫ g, b g ∂μ)=1)
    (hI : ∀ e e' η η', z.E.hilbert.inner (T e η) (T e' η') =
      y.E.hilbert.inner η (y.representation (x.E.hilbert.inner e e') η'))
    (hD : Dense (Submodule.span 𝕜 (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V => T p.1 p.2) : Set z.E.hilbert.V))
    (hAct : ∀ g e η, z.E.act g (T e η)=T (x.E.act g e) (y.E.act g η))
    (hConn : ∀ e, (T e).comp y.operator.val-z.operator.val.comp (T (x.grading.val e)) ∈
      y.E.hilbert.mixedCompactOperators z.E.hilbert) :
    ∀ e, (T e).comp (smoothOperator μ y b).val-
      (smoothOperator μ z b).val.comp (T (x.grading.val e)) ∈
      y.E.hilbert.mixedCompactOperators z.E.hilbert := by
  let x₀ := x.toKasparovCycle
  let y₀ := y.toKasparovCycle
  let z₀ := z.toKasparovCycle
  let yS := smoothCycle μ y hy b hb
  let zS := smoothCycle μ z hz b hb
  let ySOp : y.E.hilbert.adjointable := yS.operator
  let zSOp : z.E.hilbert.adjointable := zS.operator
  let U := carrierEquivOfInner (d := x₀) (c := y₀) (e := z₀) (Y := T) hI hD
  let Q := conjAdj U (carrierEquivOfInner_inner hI hD) z.operator
  have hConn₀ : y₀.GeneralTensorConnection x₀ Q := carrierEquivOfInner_connection hI hD z.operator hConn
  have hCol (e : x.E.hilbert.V) : (y₀.generalTensorCreation x.E.hilbert e).comp (ySOp.val-y.operator.val) ∈
      y.E.hilbert.mixedCompactOperators (y₀.tensorHilbert x.E.hilbert) := by
    apply y₀.generalTensorCreation_comp_localCompact x.E.hilbert x.countablyGenerated
    exact y₀.generalAverage_left_compact μ hy b hb
  have hConnS₀ : yS.toKasparovCycle.GeneralTensorConnection x₀ Q := by
    intro e
    let J := y₀.generalTensorCreation x.E.hilbert (x.grading.val e)
    change Q.val.comp (y₀.generalTensorCreation x.E.hilbert e)-J.comp ySOp.val ∈ _
    have he : Q.val.comp (y₀.generalTensorCreation x.E.hilbert e)-J.comp ySOp.val =
        Q.val.comp (y₀.generalTensorCreation x.E.hilbert e)-J.comp y.operator.val-J.comp (ySOp.val-y.operator.val) := by
      rw [comp_sub]; abel
    rw [he]
    exact (y.E.hilbert.mixedCompactOperators (y₀.tensorHilbert x.E.hilbert)).sub_mem (hConn₀ e) (hCol _)
  let : yS.toKasparovCycle.E.StronglyContinuous := yS.continuous_module
  have hQ := yS.toKasparovCycle.averageGeneralTensorConnection_isConnection x₀ μ
    (smoothCycle_isSA μ y hy b hb) Q hConnS₀
    (continuous_subtype_val.comp (smoothCycle_orbit μ y hy b hb)) b hb
  have hAvg := carrierOfInner_average (x:=x₀) (y:=y₀) (z:=z₀) (T:=T) hI hD hAct μ z.operator b
  let : NormedSpace ℝ (y₀.tensorEquivariant x₀.E).hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
  let : IsScalarTower ℝ 𝕜 (y₀.tensorEquivariant x₀.E).hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let Qavg : (y₀.tensorHilbert x₀.E.hilbert).adjointable := (y₀.tensorEquivariant x₀.E).averageAdjointableL1 μ Q b
  let Qs : (y₀.tensorHilbert x₀.E.hilbert).adjointable := conjAdj U (carrierEquivOfInner_inner hI hD) zSOp
  have hAvg' : Qs=Qavg := hAvg
  have hQavg : yS.toKasparovCycle.GeneralTensorConnection x₀ Qavg := hQ
  have hQ' : yS.toKasparovCycle.GeneralTensorConnection x₀ Qs := hAvg'.symm ▸ hQavg
  exact carrierConnection_push (x:=x₀) (y:=yS.toKasparovCycle) (z:=z₀) (T:=T) hI hD zSOp hQ'

omit [CStarRing A] [StarModule 𝕜 A] in
theorem productWith_smoothed (hx : IsSA x) (hy : IsSA y) (hz : IsSA z)
    (b : Lp ℝ 1 μ) (hb : (∫ g, b g ∂μ)=1)
    (hT : ProductWith x.toKasparovCycle y.toKasparovCycle z.toKasparovCycle T) :
    ProductWith (smoothCycle μ x hx b hb).toKasparovCycle (smoothCycle μ y hy b hb).toKasparovCycle
      (smoothCycle μ z hz b hb).toKasparovCycle T := by
  let x₀ := x.toKasparovCycle
  let y₀ := y.toKasparovCycle
  let z₀ := z.toKasparovCycle
  let xS := smoothCycle μ x hx b hb
  let yS := smoothCycle μ y hy b hb
  let zS := smoothCycle μ z hz b hb
  let X : x₀.Operator := ⟨xS.operator,xS.toKasparovCycle.operatorPoint.property⟩
  let Y : y₀.Operator := ⟨yS.operator,yS.toKasparovCycle.operatorPoint.property⟩
  let Z : z₀.Operator := ⟨zS.operator,zS.toKasparovCycle.operatorPoint.property⟩
  change ProductWith (x₀.ofOperator X) (y₀.ofOperator Y) (z₀.ofOperator Z) T
  apply productWith_replaceOperators hT X Y Z hy (smoothCycle_isSA μ z hz b hb)
  · intro a
    change (x.operator.val-X.val.val)*x.representation a ∈ _
    rw [← neg_sub,neg_mul]
    exact x.E.hilbert.compactOperators.neg_mem (x₀.generalAverage_right_compact μ b hb a)
  · exact y₀.generalAverage_left_compact μ hy b hb
  · intro a
    change z.representation a*(z.operator.val-Z.val.val) ∈ _
    rw [← neg_sub,mul_neg]
    exact z.E.hilbert.compactOperators.neg_mem (z₀.generalAverage_left_compact μ hz b hb a)
  · intro a
    change (z.operator.val-Z.val.val)*z.representation a ∈ _
    rw [← neg_sub,neg_mul]
    exact z.E.hilbert.compactOperators.neg_mem (z₀.generalAverage_right_compact μ b hb a)
  · exact connection_smoothed μ hy hz b hb hT.1 hT.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2.1

omit [CStarRing A] [StarModule 𝕜 A] in
theorem productWith_unsmoothed_inputs (hx : IsSA x) (hy : IsSA y)
    (b : Lp ℝ 1 μ) (hb : (∫ g, b g ∂μ)=1) (hz : IsSA z)
    (hT : ProductWith (smoothCycle μ x hx b hb).toKasparovCycle (smoothCycle μ y hy b hb).toKasparovCycle
      z.toKasparovCycle T) : ProductWith x.toKasparovCycle y.toKasparovCycle z.toKasparovCycle T := by
  let x₀ := x.toKasparovCycle
  let y₀ := y.toKasparovCycle
  let z₀ := z.toKasparovCycle
  let xS := smoothCycle μ x hx b hb
  let yS := smoothCycle μ y hy b hb
  let ySOp : y.E.hilbert.adjointable := yS.operator
  let X : xS.toKasparovCycle.Operator := ⟨x.operator,x₀.operatorPoint.property⟩
  let Y : yS.toKasparovCycle.Operator := ⟨y.operator,y₀.operatorPoint.property⟩
  have hYlocal (a : B) : y.representation a*(y.operator.val-ySOp.val) ∈ y.E.hilbert.compactOperators := by
    rw [← neg_sub,mul_neg]
    exact y.E.hilbert.compactOperators.neg_mem (y₀.generalAverage_left_compact μ hy b hb a)
  have hConn (e : x.E.hilbert.V) : (T e).comp y.operator.val-z.operator.val.comp (T (x.grading.val e)) ∈
      y.E.hilbert.mixedCompactOperators z.E.hilbert := by
    have h := creation_comp_locally_compact (x:=xS.toKasparovCycle) (y:=yS.toKasparovCycle) (z:=z₀)
      hT.1 hT.2.1 (y.operator.val-ySOp.val) hYlocal e
    have he : (T e).comp y.operator.val-z.operator.val.comp (T (x.grading.val e)) =
        (T e).comp ySOp.val-z.operator.val.comp (T (x.grading.val e))+(T e).comp (y.operator.val-ySOp.val) := by
      rw [comp_sub]; abel
    rw [he]
    exact (y.E.hilbert.mixedCompactOperators z.E.hilbert).add_mem (hT.2.2.2.2.2.1 e) h
  have h := productWith_replaceOperators hT X Y z₀.operatorPoint (smoothCycle_isSA μ y hy b hb) hz
    (fun a => x₀.generalAverage_right_compact μ b hb a) hYlocal
    (fun a => by change z.representation a*(z.operator.val-z.operator.val) ∈ _; simp)
    (fun a => by change (z.operator.val-z.operator.val)*z.representation a ∈ _; simp) hConn
  change ProductWith x₀ y₀ (z₀.ofOperator z₀.operatorPoint) T
  exact h

omit [StarModule 𝕜 A] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [Fact (IsCStar 𝕜 B)] in
theorem positiveAnticommutator_unsmooth (hc : IsSA c) (b : Lp ℝ 1 μ) (hb : (∫ g, b g ∂μ)=1)
    (F : c.E.hilbert.adjointable)
    (h : ∀ a, ∃ k ∈ c.E.hilbert.compactOperators, KasparovCycle.IsPositiveOperator (M := c.E.hilbert)
      (c.representation a*((smoothOperator μ c b).val*F.val+F.val*(smoothOperator μ c b).val)*
        c.representation (star a)+k)) :
    ∀ a, ∃ k ∈ c.E.hilbert.compactOperators, KasparovCycle.IsPositiveOperator (M := c.E.hilbert)
      (c.representation a*(c.operator.val*F.val+F.val*c.operator.val)*c.representation (star a)+k) := by
  intro a
  let c₀ := c.toKasparovCycle
  let cS := smoothCycle μ c hc b hb
  let cSOp : c.E.hilbert.adjointable := cS.operator
  have h' : PositiveModuloCompact c₀ (repAdj c₀ a*(F*cSOp+cSOp*F)*repAdj c₀ (star a)) := by
    obtain ⟨k,hk,hpos⟩ := h a
    refine ⟨k,hk,?_⟩
    change KasparovCycle.IsPositiveOperator (M := c.E.hilbert)
      (c.representation a*(F.val*cSOp.val+cSOp.val*F.val)*c.representation (star a)+k)
    rw [add_comm (F.val*cSOp.val)]
    exact hpos
  obtain ⟨k,hk,hpos⟩ := localizedAnticommutator_perturb c₀ a h'
    (c₀.generalAverage_left_compact μ hc b hb a) (c₀.generalAverage_right_compact μ b hb (star a))
  exact ⟨k,hk,by rw [add_comm (c.operator.val*F.val)]; exact hpos⟩

end Smooth

end Bost.KK.Associativity
