module

public import Bost.Criterion.Universal.CompactAlgebra

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory TopologicalSpace

namespace Bost.Criterion.Universal

open KK Statement Analytic RealCStar

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    {X : Obj.{u} 𝕜 G}

structure ModuleEmbedding (E N : EquivariantHilbertModule.{u} X.alg.action) where
  map : E.hilbert.V →L[𝕜] N.hilbert.V
  adjoint : N.hilbert.V →L[𝕜] E.hilbert.V
  adjoint_inner : ∀ x y, N.hilbert.inner (map x) y = E.hilbert.inner x (adjoint y)
  left_inverse : ∀ x, adjoint (map x)=x
  equivariant : ∀ g x, map (E.act g x)=N.act g (map x)

namespace ModuleEmbedding

variable {E N L : EquivariantHilbertModule.{u} X.alg.action} (i : ModuleEmbedding E N)

local notation "M" => E.hilbert
local notation "Q" => N.hilbert

set_option backward.isDefEq.respectTransparency false

theorem inner (x y : (M).V) : (Q).inner (i.map x) (i.map y)=(M).inner x y := by
  rw [i.adjoint_inner,i.left_inverse]

theorem right (x : (M).V) (b : X.alg.carrier) : i.map ((M).right b x)=(Q).right b (i.map x) := by
  apply (Q).eq_of_inner_eq
  intro y
  apply star_injective
  rw [(Q).inner_star,(Q).inner_star,i.adjoint_inner,(M).inner_right_left,
    (Q).inner_right_left,i.adjoint_inner]

theorem adjoint_equivariant (g : G) (y : (Q).V) : i.adjoint (N.act g y)=E.act g (i.adjoint y) := by
  apply (M).eq_of_inner_eq
  intro x
  have he : i.map x=N.act g (i.map (E.act g⁻¹ x)) := by
    rw [← i.equivariant,E.act_inv]
  rw [← i.adjoint_inner,he,N.act_inner,i.adjoint_inner,
    show x=E.act g (E.act g⁻¹ x) from (E.act_inv g x).symm,E.act_inner]
  simp only [← E.act_mul,mul_inv_cancel,mul_one]

def amplifyCLM : ((M).V →L[𝕜] (M).V) →L[𝕜] ((Q).V →L[𝕜] (Q).V) :=
  ((ContinuousLinearMap.compL 𝕜 (Q).V (M).V (Q).V) i.map).comp
    ((ContinuousLinearMap.compL 𝕜 (Q).V (M).V (M).V).flip i.adjoint)

theorem amplifyCLM_apply (T : (M).V →L[𝕜] (M).V) (x : (Q).V) :
    i.amplifyCLM T x=i.map (T (i.adjoint x)) := rfl

theorem amplifyCLM_rankOne (x y : (M).V) :
    i.amplifyCLM ((M).rankOne x y)=(Q).rankOne (i.map x) (i.map y) := by
  ext z
  simp only [amplifyCLM_apply,HilbertModule.rankOne_apply,i.right,i.adjoint_inner]

theorem amplifyCLM_adjoint (T : (M).adjointable) :
    (Q).IsAdjoint (i.amplifyCLM T.val) (i.amplifyCLM (star T).val) := by
  intro x y
  simp only [amplifyCLM_apply,i.adjoint_inner]
  rw [← (Q).inner_star,i.adjoint_inner,(M).inner_star]
  exact (M).isAdjoint_star T _ _

def amplify : (M).adjointable →⋆ₙₐ[𝕜] (Q).adjointable where
  toFun T := ⟨i.amplifyCLM T.val,i.amplifyCLM (star T).val,i.amplifyCLM_adjoint T⟩
  map_zero' := Subtype.ext (map_zero i.amplifyCLM)
  map_add' S T := Subtype.ext (map_add i.amplifyCLM S.val T.val)
  map_mul' S T := by
    apply Subtype.ext
    ext x
    change i.map (S.val (T.val (i.adjoint x)))=i.map (S.val (i.adjoint (i.map (T.val (i.adjoint x)))))
    rw [i.left_inverse]
  map_smul' r T := Subtype.ext (map_smul i.amplifyCLM r T.val)
  map_star' T := Subtype.ext (((Q).isAdjoint_star _) |>.unique (i.amplifyCLM_adjoint T)).symm

theorem amplify_compact (T : compact E) : (i.amplify T.val).val ∈ (Q).compactOperators :=
  (M).mapsTo_compact Q i.amplifyCLM (fun x y => i.amplifyCLM_rankOne x y ▸ (Q).rankOne_mem_compact _ _) T.property

theorem amplify_equivariant (g : G) (T : (M).adjointable) :
    i.amplify (E.translate g T)=N.translate g (i.amplify T) := by
  apply Subtype.ext
  ext x
  change i.map (E.act g (T.val (E.act g⁻¹ (i.adjoint x)))) =
    N.act g (i.map (T.val (i.adjoint (N.act g⁻¹ x))))
  rw [i.equivariant,i.adjoint_equivariant]

variable [E.StronglyContinuous] [N.StronglyContinuous] [SeparableSpace E.hilbert.V] [SeparableSpace N.hilbert.V]

def corner : EquivHom (compactObj E) (compactObj N) where
  toHom :=
    { toFun := fun T => ⟨i.amplify T.val,i.amplify_compact T⟩
      map_zero' := Subtype.ext (map_zero i.amplify)
      map_add' S T := Subtype.ext (map_add i.amplify S.val T.val)
      map_mul' S T := Subtype.ext (map_mul i.amplify S.val T.val)
      map_smul' r T := Subtype.ext (map_smul i.amplify r T.val)
      map_star' T := Subtype.ext (map_star i.amplify T.val) }
  equivariant g T := Subtype.ext (i.amplify_equivariant g T.val)

def comp (j : ModuleEmbedding N L) : ModuleEmbedding E L where
  map := j.map.comp i.map
  adjoint := i.adjoint.comp j.adjoint
  adjoint_inner x y := (j.adjoint_inner (i.map x) y).trans (i.adjoint_inner x (j.adjoint y))
  left_inverse x := by simp only [ContinuousLinearMap.comp_apply,j.left_inverse,i.left_inverse]
  equivariant g x := by simp only [ContinuousLinearMap.comp_apply,i.equivariant,j.equivariant]

variable [L.StronglyContinuous] [SeparableSpace L.hilbert.V]

theorem corner_comp (j : ModuleEmbedding N L) : (i.comp j).corner=i.corner.comp j.corner := by
  apply EquivHom.ext
  intro T
  apply Subtype.ext
  apply Subtype.ext
  ext x
  rfl

end ModuleEmbedding

end Bost.Criterion.Universal
