module

public import Bost.Amenable.HigsonKasparovCenter
public import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def weakVector (x : H) : WeakVectors H := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H x)

def strongVector (p : WeakVectors H) : H :=
  (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual p)

theorem weakVector_strongVector (p : WeakVectors H) : weakVector H (strongVector H p) = p := by
  simp [weakVector,strongVector]

theorem strongVector_weakVector (x : H) : strongVector H (weakVector H x) = x := by
  simp [weakVector,strongVector]

theorem weakVector_apply (x y : H) : weakVector H x y = ⟪x,y⟫_ℝ := rfl

theorem strongVector_inner (p : WeakVectors H) (x : H) : ⟪strongVector H p,x⟫_ℝ = p x :=
  InnerProductSpace.toDual_symm_apply

theorem vectorRadius_weakVector (x : H) : vectorRadius H (weakVector H x) = ‖x‖ ^ 2 := by
  change ‖InnerProductSpace.toDual ℝ H x‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]

theorem norm_strongVector (p : WeakVectors H) : ‖strongVector H p‖ = ‖WeakDual.toStrongDual p‖ :=
  (InnerProductSpace.toDual ℝ H).symm.norm_map _

structure AffineData (G : Type*) [Group G] where
  linear : G →* (H ≃ₗᵢ[ℝ] H)
  cocycle : G → H
  cocycle_mul (g h : G) : cocycle (g*h) = linear g (cocycle h) + cocycle g

variable {G : Type*} [Group G] (A : AffineData H G)

omit [CompleteSpace H] in
theorem cocycle_one : A.cocycle 1 = 0 := by
  have h := A.cocycle_mul 1 1
  rw [mul_one,map_one,LinearIsometryEquiv.coe_one,id_eq] at h
  exact add_left_cancel (a := A.cocycle 1) (show A.cocycle 1 + A.cocycle 1 =
    A.cocycle 1 + 0 by rw [add_zero,← h])

def rotate (g : G) (p : WeakVectors H) : WeakVectors H :=
  weakVector H (A.linear g (strongVector H p))

def move (g : G) (p : WeakVectors H) : WeakVectors H :=
  weakVector H (A.linear g (strongVector H p) + A.cocycle g)

theorem rotate_apply (g : G) (p : WeakVectors H) (x : H) :
    rotate H A g p x = p ((A.linear g).symm x) := by
  rw [rotate,weakVector_apply,← strongVector_inner H]
  nth_rw 1 [← (A.linear g).apply_symm_apply x]
  exact (A.linear g).inner_map_map _ _

theorem move_apply (g : G) (p : WeakVectors H) (x : H) :
    move H A g p x = p ((A.linear g).symm x) + ⟪A.cocycle g,x⟫_ℝ := by
  rw [move,weakVector_apply,inner_add_left]
  exact congrArg (fun y : ℝ => y + ⟪A.cocycle g,x⟫_ℝ) (rotate_apply H A g p x)

theorem vectorRadius_rotate (g : G) (p : WeakVectors H) :
    vectorRadius H (rotate H A g p) = vectorRadius H p := by
  rw [rotate,vectorRadius_weakVector,(A.linear g).norm_map,norm_strongVector]
  rfl

theorem rotate_mul (g h : G) (p : WeakVectors H) :
    rotate H A (g*h) p = rotate H A g (rotate H A h p) := by
  rw [rotate,rotate,rotate,strongVector_weakVector,map_mul]
  rfl

theorem move_mul (g h : G) (p : WeakVectors H) :
    move H A (g*h) p = move H A g (move H A h p) := by
  rw [move,move,move,strongVector_weakVector,map_mul,A.cocycle_mul,map_add]
  congr 1
  change A.linear g (A.linear h (strongVector H p)) +
    (A.linear g (A.cocycle h) + A.cocycle g) =
    A.linear g (A.linear h (strongVector H p)) + A.linear g (A.cocycle h) + A.cocycle g
  rw [add_assoc]

def centerAction (g : G) (z : Center H) : Center H :=
  ⟨((rotate H A g z.val.1.1,move H A g z.val.1.2),
    height H z - vectorRadius H z.val.1.2 + vectorRadius H (move H A g z.val.1.2)),by
      change vectorRadius H (rotate H A g z.val.1.1) +
        vectorRadius H (move H A g z.val.1.2) ≤ _
      rw [vectorRadius_rotate]
      have h := z.property
      change vectorRadius H z.val.1.1 + vectorRadius H z.val.1.2 ≤ height H z at h
      linarith⟩

theorem centerAction_height (g : G) (z : Center H) :
    height H (centerAction H A g z) =
      height H z + 2 * z.val.1.2 ((A.linear g).symm (A.cocycle g)) + ‖A.cocycle g‖ ^ 2 := by
  change height H z - vectorRadius H z.val.1.2 + vectorRadius H (move H A g z.val.1.2) = _
  rw [move,vectorRadius_weakVector,norm_add_pow_two_real,(A.linear g).norm_map,
    ← weakVector_apply H]
  have he := rotate_apply H A g z.val.1.2 (A.cocycle g)
  change weakVector H (A.linear g (strongVector H z.val.1.2)) (A.cocycle g) = _ at he
  rw [he,norm_strongVector]
  unfold vectorRadius
  ring

@[instance_reducible]
def centerMulAction : MulAction G (Center H) where
  smul := centerAction H A
  one_smul z := by
    apply Subtype.ext
    have hp (p : WeakVectors H) : rotate H A 1 p = p := by
      rw [rotate,map_one,LinearIsometryEquiv.coe_one,id_eq,weakVector_strongVector]
    have hq (p : WeakVectors H) : move H A 1 p = p := by
      rw [move,map_one,LinearIsometryEquiv.coe_one,id_eq,cocycle_one,add_zero,weakVector_strongVector]
    change ((rotate H A 1 z.val.1.1,move H A 1 z.val.1.2),
      height H z - vectorRadius H z.val.1.2 + vectorRadius H (move H A 1 z.val.1.2)) = z.val
    rw [hp,hq,sub_add_cancel]
    rfl
  mul_smul g h z := by
    apply Subtype.ext
    apply Prod.ext
    · exact Prod.ext (rotate_mul H A g h z.val.1.1) (move_mul H A g h z.val.1.2)
    · change height H z - vectorRadius H z.val.1.2 + vectorRadius H (move H A (g*h) z.val.1.2) =
        height H z - vectorRadius H z.val.1.2 + vectorRadius H (move H A h z.val.1.2) -
          vectorRadius H (move H A h z.val.1.2) +
            vectorRadius H (move H A g (move H A h z.val.1.2))
      rw [move_mul,add_sub_cancel_right]

end Bost.Amenable.HigsonKasparov
