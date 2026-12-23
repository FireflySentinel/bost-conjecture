module

public import Definitions.TopK.SizedMap

public import Bost.TopK.Map
public import Bost.TopK.Sized

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap

namespace Bost.TopK
open Matrix Spec Telescope GenLoop

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
    {j : ℤ} {N : Type}
variable {A D : Type*} [NormedRing A] [NormedRing D] [NormedAlgebra 𝕜 A] [NormedAlgebra 𝕜 D]
    (f : A →A[𝕜] D)

omit [BottData 𝕜] in
theorem onRelabel (e : ι ≃ κ) (p : Proj A ι) : onProj f (relabel e p) = relabel e (onProj f p) := rfl

omit [BottData 𝕜] in
theorem onBlockSum (p : Proj A ι) (q : Proj A κ) :
    onProj f (blockSum p q) = blockSum (onProj f p) (onProj f q) := by
  apply Subtype.ext
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((k|k)|(k|k)) <;>
    first | rfl | exact _root_.map_zero f

omit [BottData 𝕜] in
theorem onCubes_place (e : ι ⊕ α ≃ κ) (p : Cubes A ι N) :
    onCubes f (Cubes.place e p) = Cubes.place e (onCubes f p) := by
  apply GenLoop.ext
  intro x
  change onProj f (relabel e (blockSum (p x) (reference A α))) =
    relabel e (blockSum (onProj f (p x)) (reference D α))
  rw [onRelabel,onBlockSum,onProj_ref]

theorem onCubes_susp (p : Cubes A ι N) :
    onCubes f (Cubes.susp (𝕜:=𝕜) p) = Cubes.susp (onCubes f p) :=
  GenLoop.ext _ _ fun x => onBott f (expand 1 (fun i : B 𝕜 => x (.inr i))) (p (fun i => x (.inl i)))

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

theorem map_classAt (a : ℕ) (p : Cubes A ι (axis 𝕜 j (a+1))) :
    map f j (classAt a p) = classAt a (onCubes f p) := by
  refine size_induction j a (fun a {ι} _ _ p => map f j (classAt a p) = classAt a (onCubes f p))
    ?_ ?_ p
  · intro a ι _ _ p hp
    rw [classAt_now a p hp,classAt_now a _ hp,map_classOf]
    exact congrArg classOf (onCubes_place f (fit hp) p)
  · intro a ι _ _ p ih
    rw [← classAt_susp a p,ih,← classAt_susp a (onCubes f p)]
    exact congrArg (classAt (a+1)) (onCubes_susp f p)

end Bost.TopK
