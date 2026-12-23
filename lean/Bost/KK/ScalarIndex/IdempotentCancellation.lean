module

public import Bost.Analytic.IdempotentKZero
public import Bost.Graph.Bott.Class.Iter
public import Bost.KTheory.ComplexBottCancellation

@[expose] public noncomputable section

open Matrix Bost.TopK Bost.Spec Bost.Finite Bost.KTheory
open scoped Classical

namespace Bost.KK.ScalarIndex

open Analytic

section Matrix

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

def idealMatrixIdempotent (p : B) (hp : p*p=p) : Idempotent (BanachUnitization 𝕜 B) (Fin 1) :=
  let a : Matrix (Fin 1) (Fin 1) (BanachUnitization 𝕜 B) := Matrix.of fun _ _ => includeIdeal 𝕜 p
  have ha : a*a=a := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply,Fintype.sum_unique]
    change includeIdeal 𝕜 p * includeIdeal 𝕜 p = includeIdeal 𝕜 p
    rw [← map_mul,hp]
  ⟨a,ha⟩

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

private theorem idealMatrixIdempotent_class (p : B) (hp : p*p=p) :
    idemClass 𝕜 (idealMatrixIdempotent (𝕜 := 𝕜) p hp).val (idealMatrixIdempotent p hp).property =
      (idealIdempotentKZero (𝕜 := 𝕜) p hp).val := by
  let P := idealIdempotentProjection (𝕜 := 𝕜) p hp
  have h : constCube 𝕜 P=idealIdempotentCube (𝕜 := 𝕜) p hp := GenLoop.ext _ _ fun _ => rfl
  change classAt (𝕜 := 𝕜) (j := 0) 0 (Cubes.susp (constCube 𝕜 P)) =
    classAt (𝕜 := 𝕜) (j := 0) 0 (Cubes.susp (idealIdempotentCube (𝕜 := 𝕜) p hp))
  exact congrArg (fun w => classAt (𝕜 := 𝕜) (j := 0) 0 (Cubes.susp w)) h

end Matrix

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]

local notation "U" => BanachUnitization ℂ B

def idealDifferenceCube (p q : B) (hp : p*p=p) (hq : q*q=q) : Cubes U (Fin 1) (axis ℂ 0 0) :=
  constCube ℂ (pairDifference (idealMatrixIdempotent p hp) (idealMatrixIdempotent q hq))

variable [CompleteSpace B]

theorem idealIdempotentDifference_null (p q : B) (hp : p*p=p) (hq : q*q=q)
    (h : idealIdempotentKZero (𝕜 := ℂ) p hp = idealIdempotentKZero q hq) :
    StablyNull (idealDifferenceCube p q hp hq) := by
  let e : Idempotent U (Fin 1) := idealMatrixIdempotent (𝕜 := ℂ) p hp
  let f : Idempotent U (Fin 1) := idealMatrixIdempotent (𝕜 := ℂ) q hq
  let P : Proj U (Fin 1) := pairDifference e f
  have he : idemClass ℂ e.val e.property = idemClass ℂ f.val f.property :=
    (idealMatrixIdempotent_class p hp).trans
      ((congrArg Subtype.val h).trans (idealMatrixIdempotent_class q hq).symm)
  have hP : projClass ℂ P = 0 := by
    exact (Bost.Graph.Bott.projClass_pairDifference e f).trans (sub_eq_zero.mpr he)
  let w : Cubes U (Next ℂ (Fin 1)) (axis ℂ 0 1) := Cubes.susp (idealDifferenceCube p q hp hq)
  have hw : classAt (𝕜 := ℂ) (j := 0) 0 w=0 := hP
  have hnull := stablyNull_of_classAt_zero (𝕜 := ℂ) (j := 0)
    (fun v hv => complex_stable_bott_cancel v hv) 0 w hw
  exact complex_stable_bott_cancel (idealDifferenceCube p q hp hq) hnull

end Bost.KK.ScalarIndex
