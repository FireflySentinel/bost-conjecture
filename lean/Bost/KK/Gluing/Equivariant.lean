module

public import Bost.KK.Gluing.Full

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.Gluing

open Analytic Statement

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {A B C D L : Obj.{u} 𝕜 G}

variable {R : HilbertModule.{_,_,u} 𝕜 L.alg.carrier} {P : Diagram D B C L}

structure Agreement (x : A.Cycle B) (y : A.Cycle C)
    (H : Matching P x.E.hilbert y.E.hilbert R) : Prop where
  full : H.Full
  acts (g : G) : H.Good (x.E.act g).toLinearIsometry.toContinuousLinearMap
    (y.E.act g).toLinearIsometry.toContinuousLinearMap
  grad : H.Good x.grading.val y.grading.val
  rep (a : A.alg.carrier) : H.Good (x.representation a) (y.representation a)
  op : H.Good x.operator.val y.operator.val
  sa₁ : star x.operator = x.operator
  sa₂ : star y.operator = y.operator

namespace Agreement

variable {x : A.Cycle B} {y : A.Cycle C} {H : Matching P x.E.hilbert y.E.hilbert R}
  (K : Agreement x y H)

def act (g : G) : H.vectors ≃ₗᵢ[𝕜] H.vectors where
  toFun p := ⟨(x.E.act g p.val.1, y.E.act g p.val.2), K.acts g p⟩
  invFun p := ⟨(x.E.act g⁻¹ p.val.1, y.E.act g⁻¹ p.val.2), K.acts g⁻¹ p⟩
  left_inv p := Subtype.ext (Prod.ext
    (by change x.E.act g⁻¹ (x.E.act g p.val.1) = p.val.1; rw [← x.E.act_mul, inv_mul_cancel, x.E.act_one])
    (by change y.E.act g⁻¹ (y.E.act g p.val.2) = p.val.2; rw [← y.E.act_mul, inv_mul_cancel, y.E.act_one]))
  right_inv p := Subtype.ext (Prod.ext (x.E.act_inv g p.val.1) (y.E.act_inv g p.val.2))
  map_add' _ _ := Subtype.ext (Prod.ext (map_add (x.E.act g) _ _) (map_add (y.E.act g) _ _))
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul (x.E.act g) _ _) (map_smul (y.E.act g) _ _))
  norm_map' p := by
    change ‖(x.E.act g p.val.1, y.E.act g p.val.2)‖ = ‖p.val‖
    rw [Prod.norm_def, Prod.norm_def, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

def E : EquivariantHilbertModule.{u} D.alg.action where
  hilbert := H.moduleObj
  act := K.act
  act_one p := Subtype.ext (Prod.ext (x.E.act_one _) (y.E.act_one _))
  act_mul g h p := Subtype.ext (Prod.ext (x.E.act_mul g h _) (y.E.act_mul g h _))
  act_right g p d := by
    change K.act g (H.right d p) = H.right (D.alg.action g d) (K.act g p)
    apply H.ext_vec
    · change x.E.act g (x.E.hilbert.right (P.l.toHom d) p.val.1) =
        x.E.hilbert.right (P.l.toHom (D.alg.action g d)) (x.E.act g p.val.1)
      rw [x.E.act_right, P.l.equivariant]
    · change y.E.act g (y.E.hilbert.right (P.r.toHom d) p.val.2) =
        y.E.hilbert.right (P.r.toHom (D.alg.action g d)) (y.E.act g p.val.2)
      rw [y.E.act_right, P.r.equivariant]
  act_inner g p q := by
    change H.inner (K.act g p) (K.act g q) = D.alg.action g (H.inner p q)
    apply P.ext
    · erw [H.inner_l, P.l.equivariant, H.inner_l]
      exact x.E.act_inner _ _ _
    · erw [H.inner_r, P.r.equivariant, H.inner_r]
      exact y.E.act_inner _ _ _

theorem stronglyContinuous : K.E.StronglyContinuous := by
  constructor
  intro p
  exact ((x.continuous_module.continuous_orbit (H.left p)).prodMk
    (y.continuous_module.continuous_orbit (H.rightProj p))).subtype_mk (fun g => K.acts g p)

end Agreement
end Bost.KK.Gluing
