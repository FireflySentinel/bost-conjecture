module

public import Bost.KK.Unit.RotationPath
public import Bost.KK.Unit.RepresentationPath
public import Bost.KK.Group.Inverse
public import Bost.LocallyCompact.KasparovLeftCoefficientFunctor

@[expose] public noncomputable section
open scoped unitInterval
open ContinuousLinearMap

namespace Bost.KK.Unit

open Analytic Statement Bost.KK.Group


universe w
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G]
  {B C : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  [β.StronglyContinuous] [γ.StronglyContinuous]
  (d e : ContinuousKasparovCycle.{_, _, _, _, w} β γ)

def zeroRepresentation (c : ContinuousKasparovCycle.{_, _, _, _, w} β γ) : ContinuousKasparovCycle β γ :=
  c.pullbackCoefficients (0 : B →⋆ₙₐ[𝕜] B) (fun b => by simp) (fun g b => by simp)

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [γ.StronglyContinuous] in
theorem zeroRepresentation_apply (c : ContinuousKasparovCycle.{_, _, _, _, w} β γ) (b : B) :
    (zeroRepresentation c).representation b = 0 := by
  change c.representation (0 : B) = 0
  exact map_zero _

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
    [γ.StronglyContinuous] in
theorem zeroRepresentation_degenerate (c : ContinuousKasparovCycle.{_, _, _, _, w} β γ) :
    (zeroRepresentation c).toKasparovCycle.Degenerate := by
  unfold KasparovCycle.Degenerate
  simp only [zeroRepresentation_apply,mul_zero,zero_mul,implies_true, true_and]

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [CStarRing B] in
theorem sum_zeroRepresentation_right :
    Quotient.mk (continuousKasparovHomotopySetoid β γ) (sumCycleC d (zeroRepresentation e)) =
      Quotient.mk _ d := by
  have h : Quotient.mk (continuousKasparovHomotopySetoid β γ) (sumCycleC d (zeroRepresentation e)) =
      Quotient.mk _ (sumCycleC d (zeroCycleC.{w} β γ)) :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨sumHomotopy (constantHomotopy d)
      (degenerateHomotopy (zeroRepresentation e) (zeroRepresentation_degenerate e))⟩)
  exact h.trans (CycleEquiv.mk_eq (c := sumCycleC d (zeroCycleC.{w} β γ)) (d := d)
    (zeroEquiv d.toKasparovCycle))

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [CStarRing B] in
theorem sum_zeroRepresentation_left :
    Quotient.mk (continuousKasparovHomotopySetoid β γ) (sumCycleC (zeroRepresentation d) e) =
      Quotient.mk _ e :=
  (CycleEquiv.mk_eq (c := sumCycleC (zeroRepresentation d) e) (d := sumCycleC e (zeroRepresentation d))
    (swapEquiv (zeroRepresentation d).toKasparovCycle e.toKasparovCycle)).trans
    (sum_zeroRepresentation_right e d)

namespace RotationData

variable {d e} (R : RotationData d e)

local notation "M" => d.E.hilbert
local notation "N" => e.E.hilbert
local notation "D" => SumSpace M N

def representationPath (hB : ∀ b : B, b ∈ closure
    (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * p.2) : Set B))
    (hd : star d.operator = d.operator) (he : star e.operator = e.operator) :
    RepresentationPath (sumCycleC d e) where
  repr := R.pathRepresentation
  repr_star b t := R.rotationAt_star t b
  repr_bound b t := R.rotationAt_bound t b
  repr_even b t := R.rotationAt_even t b
  repr_equivariant g b t := R.rotationAt_equivariant t g b
  compact_commutator b t := R.rotationAt_compact_commutator hd he t b
  compact_square b t := R.rotationAt_compact_square hB t b
  compact_adjoint b t := R.rotationAt_compact_adjoint hd he t b
  compact_equivariance g b t := by
    change ((show D →L[𝕜] D from (sumEquivariant d.E e.E).translateMap g
      (diagOp M N d.operator.val e.operator.val)) - diagOp M N d.operator.val e.operator.val) * R.rotationAt t b ∈ _
    rw [diagDefect_formula (d := d) (e := e)]
    exact R.rotationAt_compact_equivariance hB t g b
  continuous_defect b := by
    apply (R.continuous_rotationDefect hB b).congr
    intro p
    rw [R.rotationDefect_apply]
    change _ = ((show D →L[𝕜] D from (sumEquivariant d.E e.E).translateMap p.1
      (diagOp M N d.operator.val e.operator.val)) - diagOp M N d.operator.val e.operator.val) * R.rotationAt p.2 b
    rw [diagDefect_formula (d := d) (e := e)]

include R in
omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem sameClass (hB : ∀ b : B, b ∈ closure
    (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * p.2) : Set B))
    (hd : star d.operator = d.operator) (he : star e.operator = e.operator) :
    Quotient.mk (continuousKasparovHomotopySetoid β γ) d = Quotient.mk _ e := by
  let p := R.representationPath hB hd he
  let L := sumCycleC d (zeroRepresentation e)
  let U := sumCycleC (zeroRepresentation d) e
  have h₀ : CycleEquiv (p.pointCycle 0).toKasparovCycle L.toKasparovCycle :=
    { map := ContinuousLinearEquiv.refl 𝕜 D
      right _ _ := rfl
      inner _ _ := rfl
      action _ _ := rfl
      grading _ := rfl
      representation b x := by
        change R.rotationAt 0 b x = diagOp M N (d.representation b) (e.representation 0) x
        rw [R.rotationAt_zero,map_zero]
      operator _ := rfl }
  have h₁ : CycleEquiv (p.pointCycle 1).toKasparovCycle U.toKasparovCycle :=
    { map := ContinuousLinearEquiv.refl 𝕜 D
      right _ _ := rfl
      inner _ _ := rfl
      action _ _ := rfl
      grading _ := rfl
      representation b x := by
        change R.rotationAt 1 b x = diagOp M N (d.representation 0) (e.representation b) x
        rw [R.rotationAt_one,map_zero]
      operator _ := rfl }
  have hP : Quotient.mk (continuousKasparovHomotopySetoid β γ) (p.pointCycle 0) =
      Quotient.mk _ (p.pointCycle 1) :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨p.homotopy⟩)
  exact (sum_zeroRepresentation_right d e).symm.trans ((CycleEquiv.mk_eq (c := p.pointCycle 0) (d := L) h₀).symm.trans
    (hP.trans ((CycleEquiv.mk_eq (c := p.pointCycle 1) (d := U) h₁).trans (sum_zeroRepresentation_left d e))))

end RotationData

end Bost.KK.Unit
