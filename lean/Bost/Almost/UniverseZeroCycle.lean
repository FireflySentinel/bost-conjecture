module

public import Bost.KK.Zero
public import Bost.LocallyCompact.KasparovCycleEquiv

@[expose] public noncomputable section

open Bost.Analytic Bost.KK TopologicalSpace

namespace Bost.Almost

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [SeparableSpace B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.StronglyContinuous] [β.StronglyContinuous]

omit [SeparableSpace B] in
theorem zeroCycle_class_of_subsingleton (c : ContinuousKasparovCycle α β) (h : Subsingleton c.E.hilbert.V) :
    Quotient.mk (continuousKasparovHomotopySetoid α β) c =
      Quotient.mk _ (KK.Group.zeroCycleC α β) := by
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  let : Subsingleton c.E.hilbert.V := h
  let z := KK.Group.zeroCycleC α β
  let : Subsingleton z.E.hilbert.V := inferInstanceAs (Subsingleton PUnit)
  let e : KasparovCycleEquiv c.toKasparovCycle z.toKasparovCycle :=
    { map :=
        { toFun := fun _ => 0
          invFun := fun _ => 0
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _
          map_add' := fun _ _ => Subsingleton.elim _ _
          map_smul' := fun _ _ => Subsingleton.elim _ _
          continuous_toFun := continuous_const
          continuous_invFun := continuous_const }
      right := fun _ _ => Subsingleton.elim _ _
      inner := by
        intro x y
        rw [show x = 0 from Subsingleton.elim _ _,show y = 0 from Subsingleton.elim _ _]
        change z.E.hilbert.inner 0 0 = c.E.hilbert.inner 0 0
        simp only [HilbertModule.inner_zero_left]
      action := fun _ _ => Subsingleton.elim _ _
      grading := fun _ => Subsingleton.elim _ _
      representation := fun _ _ => Subsingleton.elim _ _
      operator := fun _ => Subsingleton.elim _ _ }
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨e.continuousHomotopy⟩)

end Bost.Almost
