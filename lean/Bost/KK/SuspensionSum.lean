module

public import Bost.KK.SuspensionCycle
public import Bost.KK.Group.Diagonal

@[expose] public section

noncomputable section
open scoped ZeroAtInfty

namespace Bost.KK.Suspension

open Bost.Analytic Statement

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

def sumEquivN (m : ℕ) (hB : IsCStar 𝕜 B) (c d : ContinuousKasparovCycle α β) :
    letI : Fact (IsCStar 𝕜 B) := ⟨hB⟩
    letI : Fact (IsCStar 𝕜 (Susp m B)) := ⟨isCStar_c0 hB⟩
    Group.CycleEquiv (suspCycle hB m (Group.sumCycleC c d)).toKasparovCycle
      (Group.sumCycleC (suspCycle hB m c) (suspCycle hB m d)).toKasparovCycle := by
  letI : Fact (IsCStar 𝕜 B) := ⟨hB⟩
  letI : Fact (IsCStar 𝕜 (Susp m B)) := ⟨isCStar_c0 hB⟩
  let M := c.E.hilbert
  let N := d.E.hilbert
  let Ms := Suspension.c0Module hB M (openCube m)
  let Ns := Suspension.c0Module hB N (openCube m)
  let S := Group.SumSpace M N
  let p₁ : S →L[𝕜] M.V := (ContinuousLinearMap.fst 𝕜 M.V N.V).comp (Group.sumToProd M N)
  let p₂ : S →L[𝕜] N.V := (ContinuousLinearMap.snd 𝕜 M.V N.V).comp (Group.sumToProd M N)
  let j₁ : M.V →L[𝕜] S := (Group.prodToSum M N).comp (ContinuousLinearMap.inl 𝕜 M.V N.V)
  let j₂ : N.V →L[𝕜] S := (Group.prodToSum M N).comp (ContinuousLinearMap.inr 𝕜 M.V N.V)
  let F : C₀(openCube m, S) →L[𝕜] Group.SumSpace Ms Ns :=
    (Group.prodToSum Ms Ns).comp ((Suspension.constField p₁).prod (Suspension.constField p₂))
  let R : Group.SumSpace Ms Ns →L[𝕜] C₀(openCube m, S) :=
    ((Suspension.constField j₁).comp ((ContinuousLinearMap.fst 𝕜 Ms.V Ns.V).comp (Group.sumToProd Ms Ns))) +
    ((Suspension.constField j₂).comp ((ContinuousLinearMap.snd 𝕜 Ms.V Ns.V).comp (Group.sumToProd Ms Ns)))
  let L : C₀(openCube m, S) ≃ₗ[𝕜] Group.SumSpace Ms Ns :=
    { F.toLinearMap with
      invFun := R
      left_inv := by
        intro a
        exact ZeroAtInftyContinuousMap.ext fun t => Group.SumSpace.ext (add_zero _) (zero_add _)
      right_inv := by
        intro a
        exact Group.SumSpace.ext (ZeroAtInftyContinuousMap.ext fun t => add_zero _)
          (ZeroAtInftyContinuousMap.ext fun t => zero_add _) }
  let E : C₀(openCube m, S) ≃L[𝕜] Group.SumSpace Ms Ns :=
    { toLinearEquiv := L
      continuous_toFun := F.continuous
      continuous_invFun := R.continuous }
  refine
    { map := E
      right := fun x b => Group.SumSpace.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
        (ZeroAtInftyContinuousMap.ext fun _ => rfl)
      inner := fun x y => ZeroAtInftyContinuousMap.ext fun _ => rfl
      action := fun g x => Group.SumSpace.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
        (ZeroAtInftyContinuousMap.ext fun _ => rfl)
      grading := fun x => Group.SumSpace.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
        (ZeroAtInftyContinuousMap.ext fun _ => rfl)
      representation := fun a x => Group.SumSpace.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
        (ZeroAtInftyContinuousMap.ext fun _ => rfl)
      operator := fun x => Group.SumSpace.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
        (ZeroAtInftyContinuousMap.ext fun _ => rfl) }

abbrev sumEquiv (hB : IsCStar 𝕜 B) (c d : ContinuousKasparovCycle α β) := sumEquivN 1 hB c d

end Bost.KK.Suspension
