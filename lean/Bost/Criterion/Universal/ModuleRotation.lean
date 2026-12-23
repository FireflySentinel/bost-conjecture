module

public import Bost.Criterion.Universal.ModuleCorner
public import Bost.KK.Group.Inverse

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped unitInterval

namespace Bost.Criterion.Universal.ModuleEmbedding

open KK Statement Analytic Group

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    {X : Obj.{u} 𝕜 G} {E N : EquivariantHilbertModule.{u} X.alg.action}
    (i j : ModuleEmbedding E N)
    (hij : ∀ x, i.adjoint (j.map x)=0) (hji : ∀ x, j.adjoint (i.map x)=0)

set_option backward.isDefEq.respectTransparency false

private theorem rotCos_star (t : I) : star (rotCos (𝕜:=𝕜) t)=rotCos t := by
  rw [rotCos,RCLike.star_def,RCLike.conj_ofReal]

private theorem rotSin_star (t : I) : star (rotSin (𝕜:=𝕜) t)=rotSin t := by
  rw [rotSin,RCLike.star_def,RCLike.conj_ofReal]

def rotation (t : I) : ModuleEmbedding E N where
  map := rotCos (𝕜:=𝕜) t • i.map + rotSin (𝕜:=𝕜) t • j.map
  adjoint := rotCos (𝕜:=𝕜) t • i.adjoint + rotSin (𝕜:=𝕜) t • j.adjoint
  adjoint_inner x y := by
    simp only [add_apply,smul_apply,N.hilbert.inner_add_left,
      N.hilbert.inner_smul_left,rotCos_star,rotSin_star,i.adjoint_inner,j.adjoint_inner,
      E.hilbert.inner_add,E.hilbert.inner_smul]
  left_inverse x := by
    simp only [add_apply,smul_apply,map_add,map_smul,
      i.left_inverse,j.left_inverse,hij,hji,smul_zero,add_zero,zero_add,smul_smul,← add_smul,rot_sum_squares,one_smul]
  equivariant g x := by
    change rotCos (𝕜:=𝕜) t • i.map (E.act g x)+rotSin (𝕜:=𝕜) t • j.map (E.act g x)=
      N.act g (rotCos (𝕜:=𝕜) t • i.map x+rotSin (𝕜:=𝕜) t • j.map x)
    rw [i.equivariant,j.equivariant,map_add,map_smul,map_smul]

theorem rotation_zero_map : (rotation i j hij hji 0).map=i.map := by
  simp [rotation,rotCos,rotSin]

theorem rotation_zero_adjoint : (rotation i j hij hji 0).adjoint=i.adjoint := by
  simp [rotation,rotCos,rotSin]

theorem rotation_one_map : (rotation i j hij hji 1).map=j.map := by
  simp [rotation,rotCos,rotSin]

theorem rotation_one_adjoint : (rotation i j hij hji 1).adjoint=j.adjoint := by
  simp [rotation,rotCos,rotSin]

theorem continuous_rotation_map : Continuous fun t => (rotation i j hij hji t).map :=
  ((continuous_rotCos (𝕜:=𝕜)).smul (continuous_const (y:=i.map))).add
    ((continuous_rotSin (𝕜:=𝕜)).smul (continuous_const (y:=j.map)))

theorem continuous_rotation_adjoint : Continuous fun t => (rotation i j hij hji t).adjoint :=
  ((continuous_rotCos (𝕜:=𝕜)).smul (continuous_const (y:=i.adjoint))).add
    ((continuous_rotSin (𝕜:=𝕜)).smul (continuous_const (y:=j.adjoint)))

variable [E.StronglyContinuous] [N.StronglyContinuous] [SeparableSpace E.hilbert.V] [SeparableSpace N.hilbert.V]

theorem rotation_corner_zero : (rotation i j hij hji 0).corner=i.corner := by
  apply EquivHom.ext
  intro T
  apply Subtype.ext
  apply Subtype.ext
  ext x
  change (rotation i j hij hji 0).map (T.val.val ((rotation i j hij hji 0).adjoint x))=i.map (T.val.val (i.adjoint x))
  rw [rotation_zero_map,rotation_zero_adjoint]

theorem rotation_corner_one : (rotation i j hij hji 1).corner=j.corner := by
  apply EquivHom.ext
  intro T
  apply Subtype.ext
  apply Subtype.ext
  ext x
  change (rotation i j hij hji 1).map (T.val.val ((rotation i j hij hji 1).adjoint x))=j.map (T.val.val (j.adjoint x))
  rw [rotation_one_map,rotation_one_adjoint]

theorem continuous_rotation_corner : Continuous fun p : I × compact E => (rotation i j hij hji p.1).corner.toHom p.2 := by
  have hm : Continuous fun p : I × compact E => (rotation i j hij hji p.1).map :=
    (continuous_rotation_map i j hij hji).comp continuous_fst
  have ha : Continuous fun p : I × compact E => (rotation i j hij hji p.1).adjoint :=
    (continuous_rotation_adjoint i j hij hji).comp continuous_fst
  have hT : Continuous fun p : I × compact E => p.2.val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have h₁ : Continuous fun p : I × compact E => p.2.val.val.comp (rotation i j hij hji p.1).adjoint :=
    ((ContinuousLinearMap.compL 𝕜 N.hilbert.V E.hilbert.V E.hilbert.V).continuous.comp hT).clm_apply ha
  have h₂ : Continuous fun p : I × compact E => (rotation i j hij hji p.1).map.comp
      (p.2.val.val.comp (rotation i j hij hji p.1).adjoint) :=
    ((ContinuousLinearMap.compL 𝕜 N.hilbert.V E.hilbert.V N.hilbert.V).continuous.comp hm).clm_apply h₁
  exact (h₂.subtype_mk _).subtype_mk _

end Bost.Criterion.Universal.ModuleEmbedding
