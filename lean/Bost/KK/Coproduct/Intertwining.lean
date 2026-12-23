module

public import Bost.KK.Coproduct.Transform

@[expose] public noncomputable section

namespace Bost.KK.Coproduct

open Analytic Statement

universe u v w w'


variable {𝕜 : Type} [RCLike 𝕜] {B : Type u} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] {M : HilbertModule.{0,u,w} 𝕜 B}

theorem transform_relation (T : M.adjointable) (hs : star T = T) (x : M.V) :
    (transform T).val x + T.val (T.val ((transform T).val x)) = T.val x + T.val x :=
  congrArg (fun L => L.val x) (mul_transform T (denominator_unit T hs))

theorem transform_unique (T : M.adjointable) (hs : star T = T) (x y : M.V)
    (h : y + T.val (T.val y) = T.val x + T.val x) : y = (transform T).val x := by
  have e : (1 + T*T).val y = (1 + T*T).val ((transform T).val x) :=
    h.trans (transform_relation T hs x).symm
  have v := congrArg (Ring.inverse (1+T*T)).val e
  change (Ring.inverse (1+T*T) * (1+T*T)).val y =
    (Ring.inverse (1+T*T) * (1+T*T)).val ((transform T).val x) at v
  rw [Ring.inverse_mul_cancel _ (denominator_unit T hs)] at v
  exact v

variable {C : Type v} [NonUnitalNormedRing C] [StarRing C] [CStarRing C]
  [NormedSpace 𝕜 C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C]
  [CompleteSpace C] [Fact (IsCStar 𝕜 C)] {N : HilbertModule.{0,v,w'} 𝕜 C}

theorem transform_intertwine {T : M.adjointable} {S : N.adjointable}
    (ht : star T = T) (hs : star S = S) (f : M.V →L[𝕜] N.V)
    (hf : ∀ x, f (T.val x) = S.val (f x)) (x : M.V) :
    f ((transform T).val x) = (transform S).val (f x) := by
  apply transform_unique S hs
  have h := congrArg f (transform_relation T ht x)
  rwa [map_add, map_add, hf, hf, hf] at h

end Bost.KK.Coproduct
