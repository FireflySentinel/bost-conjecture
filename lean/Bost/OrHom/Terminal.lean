import Bost.OrHom.Point

/-! # The homology of a point is the topological K-group of the ℓ¹ group algebra -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.OrHom
open Spec Strict
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}

def eraseCone : Cone 𝕜 G Pt j (StablePi 𝕜 G Pt j) where
  value := fun a {_} [_] [_] p => ((canonical j).atLevel a).value (erasePi p)
  mul := by
    intro a ι _ _ p q
    have he : erasePi (p*q) = erasePi p * erasePi q := Coeff.onPi_mul _ _ _ _ _
    rw [he]
    exact ((canonical j).atLevel a).mul _ _
  padR := by
    intro a ι κ _ _ _ _ p
    rw [erase_cls,erase_cls,erase_right]
    exact ((canonical j).atLevel a).right _
  padL := by
    intro a ι κ _ _ _ _ p
    rw [erase_cls,erase_cls,erase_left]
    exact ((canonical j).atLevel a).left _
  bott := by
    intro a ι _ _ p
    change ((canonical j).atLevel (a+1)).value (mark (erase (susp p))) =
      ((canonical j).atLevel a).value (mark (erase p))
    exact (congrArg (fun z => ((canonical j).atLevel (a+1)).value (mark z))
      (erase_susp p)).trans ((canonical j).susp a _)

def putCone : SpectrumCocone 𝕜 G Pt j (H 𝕜 G Pt j) where
  atLevel a := {
    value := fun p => level a (putPi p)
    mul := by
      intro ι _ _ p q
      have he : putPi (p*q) = putPi p * putPi q := Coeff.onPi_mul _ _ _ _ _
      rw [he,level_mul]
    right := by
      intro ι κ _ _ _ _ p
      rw [put_mark,put_mark,put_right,level_right]
    left := by
      intro ι κ _ _ _ _ p
      rw [put_mark,put_mark,put_left,level_left] }
  susp := by
    intro a ι _ _ p
    change level (j:=j) (a+1) (cls (put (suspend p))) = level a (cls (put p))
    exact (congrArg (fun z => level (j:=j) (a+1) (cls z)) (put_susp p)).trans (level_susp a _)

theorem eraseCone_level (a : ℕ) (p : OrbitPi 𝕜 G Pt ι (axis 𝕜 j (a+1))) :
    eraseCone.lift (level a p) = incl (a+1) (includePi (erasePi p)) :=
  eraseCone.lift_level a p

theorem putCone_level (a : ℕ) (p : PiN 𝕜 G Pt ι (axis 𝕜 j (a+1))) :
    putCone.lift (incl (a+1) (includePi p)) = level a (putPi p) :=
  putCone.lift_apply a p

theorem from_point_to_point :
    putCone.lift.comp eraseCone.lift = AddMonoidHom.id (H 𝕜 G Pt j) := by
  apply hom_ext
  intro a ι _ _ p
  rw [AddMonoidHom.comp_apply,eraseCone_level,putCone_level,putPi_erasePi,AddMonoidHom.id_apply]

theorem to_point_from_point :
    eraseCone.lift.comp putCone.lift = AddMonoidHom.id (StablePi 𝕜 G Pt j) := by
  apply stable_ext
  intro a ι _ _ p
  change eraseCone.lift (putCone.lift (incl (a+1) (includePi (mark p)))) =
    incl (a+1) (includePi (mark p))
  rw [putCone_level,eraseCone_level,erasePi_putPi]

def terminalEquiv : H 𝕜 G Pt j ≃+ StablePi 𝕜 G Pt j where
  toFun := eraseCone.lift
  invFun := putCone.lift
  left_inv x := DFunLike.congr_fun from_point_to_point x
  right_inv x := DFunLike.congr_fun to_point_from_point x
  map_add' := _root_.map_add _

theorem terminalEquiv_level (a : ℕ) (p : OrbitLoop 𝕜 G Pt ι (axis 𝕜 j (a+1))) :
    terminalEquiv (level a (cls p)) = incl (a+1) (Stage.ofLoop (erase p)).cls :=
  eraseCone_level _ _

end Bost.OrHom
