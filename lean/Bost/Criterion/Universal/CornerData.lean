module

public import Bost.Criterion.Universal.CompactAlgebra
public import Bost.Criterion.Diagonal

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory TopologicalSpace

namespace Bost.Criterion.Universal

open KK Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)

structure CornerData where
  E : EquivariantHilbertModule.{u} X.alg.action
  [strong : E.StronglyContinuous]
  [separable : SeparableSpace E.hilbert.V]
  countablyGenerated : E.hilbert.CountablyGenerated
  create : X.alg.carrier →L[𝕜] E.hilbert.V
  annihilate : E.hilbert.V →L[𝕜] X.alg.carrier
  adjoint : ∀ b x, E.hilbert.inner (create b) x = star b * annihilate x
  annihilate_create : ∀ b, annihilate (create b) = b
  create_equivariant : ∀ g b, E.act g (create b) = create (X.alg.action g b)
  annihilate_equivariant : ∀ g x, annihilate (E.act g x) = X.alg.action g (annihilate x)

attribute [instance] CornerData.strong CornerData.separable

namespace CornerData

variable {X} (D : CornerData X)

local instance : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

local notation "B" => X.alg.carrier
local notation "M" => D.E.hilbert

set_option backward.isDefEq.respectTransparency false

theorem create_inner (b c : B) : (M).inner (D.create b) (D.create c) = star b * c := by
  rw [D.adjoint,D.annihilate_create]

theorem create_right (b c : B) : (M).right b (D.create c) = D.create (c*b) := by
  apply (M).eq_of_inner_eq
  intro x
  rw [(M).inner_right]
  have h (d : B) : (M).inner x (D.create d) = star (D.annihilate x) * d := by
    rw [← (M).inner_star,D.adjoint,star_mul,star_star]
  rw [h c,h (c*b),mul_assoc]

theorem annihilate_right (b : B) (x : (M).V) : D.annihilate ((M).right b x) = D.annihilate x * b := by
  let z := D.annihilate ((M).right b x) - D.annihilate x * b
  have h : star z * z = 0 := by
    rw [show star z * z = star z * D.annihilate ((M).right b x) - star z * (D.annihilate x*b) from mul_sub _ _ _,
      ← D.adjoint,(M).inner_right,D.adjoint,mul_assoc,sub_self]
  have hn := CStarRing.norm_star_mul_self (x := z)
  rw [h,norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_self_eq_zero.mp hn.symm)))

def cornerOp (b : B) : (M).V →L[𝕜] (M).V :=
  (D.create).comp ((selfLeft (𝕜 := 𝕜) b).comp (D.annihilate))

theorem cornerOp_apply (b : B) (x : (M).V) : cornerOp D b x = D.create (b*D.annihilate x) := rfl

theorem cornerOp_adjoint (b : B) : (M).IsAdjoint (cornerOp D b) (cornerOp D (star b)) := by
  intro x y
  rw [cornerOp_apply,cornerOp_apply,D.adjoint,star_mul]
  have h (d : B) : (M).inner x (D.create d) = star (D.annihilate x) * d := by
    rw [← (M).inner_star,D.adjoint,star_mul,star_star]
  rw [h,mul_assoc]

def cornerAdj (b : B) : (M).adjointable := ⟨cornerOp D b,cornerOp D (star b),cornerOp_adjoint D b⟩

def cornerAdjHom : B →⋆ₙₐ[𝕜] ↥((M).adjointable) where
  toFun := cornerAdj D
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun x => by
    change cornerOp D 0 x = 0
    rw [cornerOp_apply,zero_mul,map_zero])
  map_add' a b := Subtype.ext (ContinuousLinearMap.ext fun x => by
    change cornerOp D (a+b) x = cornerOp D a x + cornerOp D b x
    rw [cornerOp_apply,cornerOp_apply,cornerOp_apply,add_mul,map_add])
  map_smul' r b := Subtype.ext (ContinuousLinearMap.ext fun x => by
    change cornerOp D (r • b) x = r • cornerOp D b x
    rw [cornerOp_apply,cornerOp_apply,smul_mul_assoc,map_smul])
  map_mul' a b := Subtype.ext (ContinuousLinearMap.ext fun x => by
    change cornerOp D (a*b) x = cornerOp D a (cornerOp D b x)
    rw [cornerOp_apply,cornerOp_apply,cornerOp_apply,D.annihilate_create,mul_assoc])
  map_star' b := Subtype.ext (((M).isAdjoint_star (cornerAdj D b)).unique (cornerOp_adjoint D b)).symm

theorem corner_mem_compact (b : B) : (cornerAdjHom D b).val ∈ (M).compactOperators := by
  let L : B →L[𝕜] ((M).V →L[𝕜] (M).V) :=
    (ContinuousLinearMap.compL 𝕜 (M).V B (M).V (D.create)).comp
      (((ContinuousLinearMap.compL 𝕜 (M).V B B).flip (D.annihilate)).comp (ContinuousLinearMap.mul 𝕜 B))
  have hspan : Submodule.span 𝕜 (Set.range fun p : B × B => p.1*star p.2) ≤ (M).compactOperators.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    change cornerOp D (a*star b) ∈ (M).compactOperators
    have h : cornerOp D (a*star b) = (M).rankOne (D.create a) (D.create b) := by
      apply ContinuousLinearMap.ext
      intro x
      rw [cornerOp_apply,(M).rankOne_apply,D.adjoint,D.create_right,mul_assoc]
    rw [h]
    exact (M).rankOne_mem_compact _ _
  exact closure_minimal (fun a ha => hspan ha) ((M).isClosed_compactOperators.preimage L.continuous)
    (KK.RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 b)


def corner : EquivHom X (compactObj D.E) where
  toHom :=
    { toFun := fun b => ⟨cornerAdjHom D b,corner_mem_compact D b⟩
      map_zero' := Subtype.ext (map_zero (cornerAdjHom D))
      map_add' a b := Subtype.ext (map_add (cornerAdjHom D) a b)
      map_mul' a b := Subtype.ext (map_mul (cornerAdjHom D) a b)
      map_smul' r b := Subtype.ext (map_smul (cornerAdjHom D) r b)
      map_star' b := Subtype.ext (map_star (cornerAdjHom D) b) }
  equivariant g b := by
    apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
    change cornerOp D (X.alg.action g b) x = D.E.translateMap g (cornerOp D b) x
    rw [EquivariantHilbertModule.translateMap_apply,cornerOp_apply,cornerOp_apply,D.create_equivariant,
      D.annihilate_equivariant, map_mul (X.alg.action g),← X.alg.action.mul_apply,mul_inv_cancel,X.alg.action.one_apply]

end CornerData
end Bost.Criterion.Universal
