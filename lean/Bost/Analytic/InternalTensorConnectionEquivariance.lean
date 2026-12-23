module

public import Bost.Analytic.InternalTensorConnectionDefects
public import Bost.Analytic.InternalTensorAction

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [StarRing B] [CStarRing B] {β : IsometricAction 𝕜 G B}
    (E F : EquivariantHilbertModule β)

theorem translateMixed_mem_compact (g : G) {T : E.hilbert.V →L[𝕜] F.hilbert.V}
    (hT : T ∈ E.hilbert.mixedCompactOperators F.hilbert) :
    ((F.act g).toContinuousLinearEquiv.toContinuousLinearMap.comp T).comp
      (E.act g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap ∈ E.hilbert.mixedCompactOperators F.hilbert := by
  let L := (F.act g).toContinuousLinearEquiv.toContinuousLinearMap
  let R := (E.act g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
  let U := ((compL 𝕜 E.hilbert.V E.hilbert.V F.hilbert.V).flip R).comp
    (compL 𝕜 E.hilbert.V F.hilbert.V F.hilbert.V L)
  change U T ∈ E.hilbert.mixedCompactOperators F.hilbert
  have hSpan : Submodule.span 𝕜
      (Set.range fun p : F.hilbert.V × E.hilbert.V => E.hilbert.mixedRankOne F.hilbert p.1 p.2) ≤
      (E.hilbert.mixedCompactOperators F.hilbert).comap U.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have h : U (E.hilbert.mixedRankOne F.hilbert x y) =
        E.hilbert.mixedRankOne F.hilbert (F.act g x) (E.act g y) := by
      apply ContinuousLinearMap.ext
      intro z
      change F.act g (F.hilbert.right (E.hilbert.inner y (E.act g⁻¹ z)) x) =
        F.hilbert.right (E.hilbert.inner (E.act g y) z) (F.act g x)
      rw [F.act_right,← E.act_inner,E.act_inv]
    change U (E.hilbert.mixedRankOne F.hilbert x y) ∈ E.hilbert.mixedCompactOperators F.hilbert
    rw [h]
    exact E.hilbert.mixedRankOne_mem_compact F.hilbert _ _
  exact closure_minimal hSpan ((Submodule.isClosed_topologicalClosure _).preimage U.continuous) hT

end Bost.Analytic.EquivariantHilbertModule

namespace Bost.Analytic.KasparovCycle

variable {G A B C : Type*} [Group G] [NonUnitalCStarAlgebra A] [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    (c : KasparovCycle β γ) (hunit : c.representation 1=1) (d : KasparovCycle α β)

local notation "M" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit (M)
local notation "ET" => c.equivariantInternalTensor hunit d.E

abbrev equivarianceColumn (x : (M).V) : (N).V →L[ℂ] (T).V := c.tensorCreation hunit (M) x
local notation "col" => equivarianceColumn c hunit d

abbrev translateOnTensor (g : G) (Q : (T).adjointable) : (T).adjointable := (ET).translate g Q


theorem compact_connectionEquivariance_after_amplification (Q : (T).adjointable)
    (hConn : ∀ x, Q.val.comp ((col) x)-((col) (d.grading.val x)).comp c.operator.val ∈
      (N).mixedCompactOperators (T)) (g : G) (U : (M).adjointable) (hU : U.val ∈ (M).compactOperators) :
    ((c.translateOnTensor hunit d g Q-Q).val).comp
      ((c.completedAmplificationHom hunit (M) U).val) ∈ (T).compactOperators := by
  refine c.compact_after_amplification_of_creation hunit (M) (c.translateOnTensor hunit d g Q-Q).val
    (fun x => ?_) U hU
  let I := (N).mixedCompactOperators (T)
  let x' := d.E.act g⁻¹ x
  let F := c.operator.val
  let L : (T).V →L[ℂ] (T).V := ((ET).act g).toContinuousLinearEquiv.toContinuousLinearMap
  let R : (N).V →L[ℂ] (N).V := (c.E.act g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
  let E (y : (M).V) := Q.val.comp ((col) y)-((col) (d.grading.val y)).comp F
  let D : (N).V →L[ℂ] (N).V := c.E.translateMap g F-F
  have hD : D ∈ (N).compactOperators := by
    have h := c.compact_equivariance g (1 : B)
    simpa only [D,F,hunit,mul_one] using h
  have h₁ : (L.comp (E x')).comp R ∈ I := c.E.translateMixed_mem_compact (ET) g (hConn x')
  have h₂ : ((col) (d.grading.val x)).comp D ∈ I :=
    (N).comp_compact_mem_mixedCompact (T) ((col) (d.grading.val x))
      (fun y b => (c.tensorCreation_right hunit (M) _ y b).symm) hD
  have hΓ : d.E.act g (d.grading.val x')=d.grading.val x :=
    congrArg (fun S : (M).adjointable => S.val x) (d.grading_equivariant g)
  have hCo (y : (M).V) (z : (N).V) : (ET).act g ((col) y z) = (col) (d.E.act g y) (c.E.act g z) :=
    c.completedTensorAction_creation hunit d.E g y z
  have hL (y : (M).V) (z : (N).V) : L ((col) y z) = (col) (d.E.act g y) (c.E.act g z) := hCo y z
  have hx (z : (N).V) : (ET).act g⁻¹ ((col) x z) = (col) x' (c.E.act g⁻¹ z) :=
    c.completedTensorAction_creation hunit d.E g⁻¹ x z
  have hEq : (c.translateOnTensor hunit d g Q-Q).val.comp ((col) x) =
      (L.comp (E x')).comp R+((col) (d.grading.val x)).comp D-E x := by
    apply ContinuousLinearMap.ext
    intro z
    change L (Q.val ((ET).act g⁻¹ ((col) x z)))-Q.val ((col) x z) =
      L (Q.val ((col) x' (c.E.act g⁻¹ z))-((col) (d.grading.val x')) (F (c.E.act g⁻¹ z))) +
        ((col) (d.grading.val x)) (c.E.act g (F (c.E.act g⁻¹ z))-F z) -
        (Q.val ((col) x z)-((col) (d.grading.val x)) (F z))
    rw [hx,map_sub,hL,hΓ,map_sub]
    abel
  rw [hEq]
  exact I.sub_mem (I.add_mem h₁ h₂) (hConn x)

end Bost.Analytic.KasparovCycle
