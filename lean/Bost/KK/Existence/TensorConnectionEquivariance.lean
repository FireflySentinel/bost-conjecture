module

public import Bost.KK.Existence.TensorConnectionDefects
public import Bost.LocallyCompact.KasparovAveragingCompact
public import Bost.Analytic.InternalTensorConnectionEquivariance

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle

open Bost.KK.Fiber Bost.Statement ContinuousLinearMap Bost.KK.Uniqueness Filter MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Topology

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCycle β γ)
  (M : HilbertModule 𝕜 B)


variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A} (d : KasparovCycle α β)

local notation "M'" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "T" => c.tensorHilbert (M')
local notation "ET" => c.tensorEquivariant d.E
local notation "col" => c.generalTensorCreation (M')
local notation "amp" => c.tensorAmpHom (M')

def GeneralTensorConnection (Q : (T).adjointable) : Prop :=
  ∀ x, Q.val.comp (col x)-(col (d.grading.val x)).comp c.operator.val ∈ (N).mixedCompactOperators (T)

omit [CStarRing A] in
theorem tensorConnection_translated (hc : star c.operator=c.operator) (Q : (T).adjointable)
    (hConn : c.GeneralTensorConnection d Q) (g : G) :
    c.GeneralTensorConnection d ((ET).translate g Q) := by
  intro x
  let I := (N).mixedCompactOperators (T)
  let x' := d.E.act g⁻¹ x
  let F := c.operator.val
  let L : (T).V →L[𝕜] (T).V := ((ET).act g).toContinuousLinearEquiv.toContinuousLinearMap
  let R : (N).V →L[𝕜] (N).V := (c.E.act g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
  let E (y : (M').V) := Q.val.comp (col y)-(col (d.grading.val y)).comp F
  let D : (N).V →L[𝕜] (N).V := c.E.translateMap g F-F
  let D' : (N).adjointable := c.E.translate g c.operator-c.operator
  have hD' : star D'=D' := by
    have h := c.E.translate_isAdjoint g ((N).isAdjoint_star c.operator)
    rw [hc] at h
    have ht : star (c.E.translate g c.operator)=c.E.translate g c.operator := Subtype.ext (((N).isAdjoint_star _).unique h)
    dsimp only [D']; rw [star_sub,ht,hc]
  have hD (b : B) : c.representation b*D ∈ (N).compactOperators := by
    have hK : (D'*repAdj c (star b)).val ∈ (N).compactOperators := c.compact_equivariance g (star b)
    have h := star_val_mem_compact (N) hK
    rw [star_mul,hD',repAdj_star,star_star] at h
    exact h
  have h₁ : (L.comp (E x')).comp R ∈ I := c.E.translateMixed_mem_compact (ET) g (hConn x')
  have h₂ : (col (d.grading.val x)).comp D ∈ I := c.generalTensorCreation_comp_localCompact (M') d.countablyGenerated D hD _
  have hΓ : d.E.act g (d.grading.val x')=d.grading.val x :=
    congrArg (fun S : (M').adjointable => S.val x) (d.grading_equivariant g)
  have hL (y : (M').V) (z : (N).V) : L (col y z)=col (d.E.act g y) (c.E.act g z) :=
    c.tensorEquivariant_creation d.E g y z
  have hx (z : (N).V) : (ET).act g⁻¹ (col x z)=col x' (c.E.act g⁻¹ z) :=
    c.tensorEquivariant_creation d.E g⁻¹ x z
  let U : (T).adjointable := (ET).translate g Q
  have hEq : U.val.comp (col x)-(col (d.grading.val x)).comp F =
      (L.comp (E x')).comp R+(col (d.grading.val x)).comp D := by
    ext z
    change L (Q.val ((ET).act g⁻¹ (col x z)))-col (d.grading.val x) (F z) =
      L (Q.val (col x' (c.E.act g⁻¹ z))-col (d.grading.val x') (F (c.E.act g⁻¹ z))) +
        col (d.grading.val x) (c.E.act g (F (c.E.act g⁻¹ z))-F z)
    rw [hx,map_sub,hL,hΓ,map_sub]
    abel
  change U.val.comp (col x)-(col (d.grading.val x)).comp F ∈ I
  rw [hEq]
  exact I.add_mem h₁ h₂

omit [CStarRing A] in
theorem tensorConnection_difference_compact (Q R : (T).adjointable)
    (hQ : c.GeneralTensorConnection d Q) (hR : c.GeneralTensorConnection d R)
    (S : (M').adjointable) (hS : S.val ∈ (M').compactOperators) :
    ((Q-R)*(amp) S).val ∈ (T).compactOperators := by
  apply c.tensorCompact_after_amplification_of_creation (M') (Q-R).val _ S hS
  intro x
  change (Q.val-R.val).comp (col x) ∈ (N).mixedCompactOperators (T)
  rw [sub_comp,show Q.val.comp (col x)-R.val.comp (col x)=
    (Q.val.comp (col x)-(col (d.grading.val x)).comp c.operator.val)-
    (R.val.comp (col x)-(col (d.grading.val x)).comp c.operator.val) by abel]
  exact (N).mixedCompactOperators (T) |>.sub_mem (hQ x) (hR x)

omit [CStarRing A] in
theorem tensorConnection_square_compact (Q : (T).adjointable) (hQ : c.GeneralTensorConnection d Q)
    (S : (M').adjointable) (hS : S.val ∈ (M').compactOperators) :
    ((Q*Q-1)*(amp) S).val ∈ (T).compactOperators :=
  c.tensorCompact_connectionSquare (M') d.countablyGenerated d.grading Q hQ d.grading_square S hS

omit [CStarRing A] in
theorem tensorConnection_commutator_compact (Q : (T).adjointable) (hQ : c.GeneralTensorConnection d Q)
    (U : (M').adjointable) (s : 𝕜) (hU : d.grading*U=s • (U*d.grading))
    (S : (M').adjointable) (hS : S.val ∈ (M').compactOperators) :
    ((Q*(amp) U-s • ((amp) U*Q))*(amp) S).val ∈ (T).compactOperators :=
  c.tensorCompact_connectionCommutator (M') d.grading Q hQ U s hU S hS

end Bost.Analytic.KasparovCycle
