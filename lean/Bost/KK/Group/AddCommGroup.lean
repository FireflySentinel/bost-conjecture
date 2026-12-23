module

public import Bost.KK.Group.Inverse

@[expose] public section

noncomputable section

namespace Bost.KK.Group

open Bost.Analytic Bost.Statement


universe w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

section Fact

variable [Fact (IsCStar 𝕜 B)]

omit [CStarRing A] in
theorem sum_left_congr {c c' : ContinuousKasparovCycle.{_, 0, _, _, w} α β} (d : ContinuousKasparovCycle.{_, 0, _, _, w} α β)
    (h : (continuousKasparovHomotopySetoid.{0, _, _, _, w} α β).r c c') :
    (continuousKasparovHomotopySetoid.{0, _, _, _, w} α β).r (sumCycleC c d) (sumCycleC c' d) := by
  change Relation.EqvGen (fun a b => Nonempty (ContinuousKasparovHomotopy a b)) c c' at h
  induction h with
  | rel _ _ k => exact Relation.EqvGen.rel _ _ ⟨sumHomotopy k.some (constantHomotopy d)⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

omit [CStarRing A] in
theorem sum_right_congr (c : ContinuousKasparovCycle.{_, 0, _, _, w} α β) {d d' : ContinuousKasparovCycle.{_, 0, _, _, w} α β}
    (h : (continuousKasparovHomotopySetoid.{0, _, _, _, w} α β).r d d') :
    (continuousKasparovHomotopySetoid.{0, _, _, _, w} α β).r (sumCycleC c d) (sumCycleC c d') := by
  change Relation.EqvGen (fun a b => Nonempty (ContinuousKasparovHomotopy a b)) d d' at h
  induction h with
  | rel _ _ k => exact Relation.EqvGen.rel _ _ ⟨sumHomotopy (constantHomotopy c) k.some⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem opposite_congr {c d : ContinuousKasparovCycle.{_, 0, _, _, w} α β}
    (h : (continuousKasparovHomotopySetoid.{0, _, _, _, w} α β).r c d) :
    (continuousKasparovHomotopySetoid.{0, _, _, _, w} α β).r c.opposite d.opposite := by
  change Relation.EqvGen (fun a b => Nonempty (ContinuousKasparovHomotopy a b)) c d at h
  induction h with
  | rel _ _ k => exact Relation.EqvGen.rel _ _ ⟨oppositeHomotopy k.some⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

variable (α β)

def classAdd (x y : ContinuousKasparovHomotopyClasses.{0, _, _, _, w} α β) : ContinuousKasparovHomotopyClasses.{0, _, _, _, w} α β :=
  Quotient.map₂ sumCycleC (fun _ _ hc _ _ hd =>
    (continuousKasparovHomotopySetoid.{0, _, _, _, w} α β).iseqv.trans (sum_left_congr _ hc)
      (sum_right_congr _ hd)) x y

def classNeg (x : ContinuousKasparovHomotopyClasses.{0, _, _, _, w} α β) : ContinuousKasparovHomotopyClasses.{0, _, _, _, w} α β :=
  Quotient.map ContinuousKasparovCycle.opposite (fun _ _ h => opposite_congr h) x

variable [α.StronglyContinuous] [β.StronglyContinuous]

@[instance_reducible] def instAddCommGroup : AddCommGroup (ContinuousKasparovHomotopyClasses.{0, _, _, _, w} α β) where
  add := classAdd α β
  zero := Quotient.mk _ (zeroCycleC.{w} α β)
  neg := classNeg α β
  add_assoc x y z := Quotient.inductionOn₃ x y z fun c d e =>
    CycleEquiv.mk_eq (c := sumCycleC (sumCycleC c d) e) (d := sumCycleC c (sumCycleC d e))
      (assocEquiv c.toKasparovCycle d.toKasparovCycle e.toKasparovCycle)
  zero_add x := Quotient.inductionOn x fun c =>
    (CycleEquiv.mk_eq (c := sumCycleC (zeroCycleC.{w} α β) c) (d := sumCycleC c (zeroCycleC.{w} α β))
      (swapEquiv _ _)).trans
      (CycleEquiv.mk_eq (c := sumCycleC c (zeroCycleC.{w} α β)) (d := c) (zeroEquiv c.toKasparovCycle))
  add_zero x := Quotient.inductionOn x fun c =>
    CycleEquiv.mk_eq (c := sumCycleC c (zeroCycleC.{w} α β)) (d := c) (zeroEquiv c.toKasparovCycle)
  add_comm x y := Quotient.inductionOn₂ x y fun c d =>
    CycleEquiv.mk_eq (c := sumCycleC c d) (d := sumCycleC d c)
      (swapEquiv c.toKasparovCycle d.toKasparovCycle)
  neg_add_cancel x := Quotient.inductionOn x fun c => by
    obtain ⟨e, ⟨h⟩, he⟩ := exists_oppositeSum_degenerate c
    refine (CycleEquiv.mk_eq (c := sumCycleC c.opposite c) (d := sumCycleC c c.opposite)
      (swapEquiv _ _)).trans (Quotient.sound ?_)
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨h⟩)
      (Relation.EqvGen.rel _ _ ⟨degenerateHomotopy e he⟩)
  nsmul := @nsmulRec _ ⟨Quotient.mk _ (zeroCycleC.{w} α β)⟩ ⟨classAdd α β⟩
  zsmul := @zsmulRec _ ⟨Quotient.mk _ (zeroCycleC.{w} α β)⟩ ⟨classAdd α β⟩ ⟨classNeg α β⟩
    (@nsmulRec _ ⟨Quotient.mk _ (zeroCycleC.{w} α β)⟩ ⟨classAdd α β⟩)

end Fact

variable (α β)

@[instance_reducible] def addCommGroupOf (h : IsCStar 𝕜 B) [α.StronglyContinuous] [β.StronglyContinuous] :
    AddCommGroup (ContinuousKasparovHomotopyClasses.{0, _, _, _, w} α β) :=
  haveI : Fact (IsCStar 𝕜 B) := ⟨h⟩
  instAddCommGroup α β

omit [CStarRing A] in
theorem mk_add_mk (h : IsCStar 𝕜 B) [α.StronglyContinuous] [β.StronglyContinuous]
    (c d : ContinuousKasparovCycle.{_, 0, _, _, w} α β) :
    letI := addCommGroupOf α β h
    haveI : Fact (IsCStar 𝕜 B) := ⟨h⟩
    (Quotient.mk _ c + Quotient.mk _ d : ContinuousKasparovHomotopyClasses.{0, _, _, _, w} α β) =
      Quotient.mk _ (sumCycleC c d) :=
  rfl

end Bost.KK.Group
