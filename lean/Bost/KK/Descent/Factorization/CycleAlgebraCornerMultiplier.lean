module

public import Bost.KK.Descent.Factorization.CycleAlgebraAction
public import Bost.KK.Descent.Factorization.CycleAlgebraCompression
public import Bost.Criterion.Universal.FullCorner

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "A" => cycleAlgebra c hc
local notation "B" => compact (Matrix2.E X)
local notation "P" => evenProjection c

set_option backward.isDefEq.respectTransparency false

local instance cycleCornerMultiplierFactIsCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleCornerMultiplierNormedAlgebraReal : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleCornerMultiplierStarModuleReal : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

def compressionCorner {Z : Obj.{u} 𝕜 G}
    (l r : Z.alg.carrier →L[𝕜] Z.alg.carrier) (h : CompressionRelations l r)
    (hl : ∀ a, ‖l a‖ ≤ ‖a‖) (hr : ∀ a, ‖r a‖ ≤ ‖a‖)
    (hgl : ∀ g a, l (Z.alg.action g a) = Z.alg.action g (l a))
    (hgr : ∀ g a, r (Z.alg.action g a) = Z.alg.action g (r a)) : CornerMultiplier Z where
  left := l
  right := r
  left_idem := h.left_idem
  right_idem := h.right_idem
  left_right := h.left_right
  left_mul := h.left_mul
  right_mul := h.right_mul
  balanced := h.balanced
  star_left := h.star_left
  star_right := h.star_right
  left_norm_le := hl
  right_norm_le := hr
  left_equivariant := hgl
  right_equivariant := hgr

theorem cycleLeft_equivariant (g : G) (a : A) :
    cycleLeft c hc (cycleAction c hc g a) = cycleAction c hc g (cycleLeft c hc a) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change Matrix2.projection X*(Matrix2.E X).translate g a.val.1.val=(Matrix2.E X).translate g (Matrix2.projection X*a.val.1.val)
    nth_rw 1 [← Matrix2.projection_equivariant X g]
    apply Subtype.ext
    exact ((Matrix2.E X).translateMap_mul g _ _).symm
  · change P*(translateAction c g a.val.2)=translateAction c g (P*a.val.2)
    calc
      _ = translateAction c g P * translateAction c g a.val.2 :=
        congrArg (fun T : D => T * translateAction c g a.val.2) (translate_evenProjection c g).symm
      _ = _ := (map_mul (translateAction c g) P a.val.2).symm

theorem cycleRight_equivariant (g : G) (a : A) :
    cycleRight c hc (cycleAction c hc g a) = cycleAction c hc g (cycleRight c hc a) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change (Matrix2.E X).translate g a.val.1.val*Matrix2.projection X=(Matrix2.E X).translate g (a.val.1.val*Matrix2.projection X)
    nth_rw 1 [← Matrix2.projection_equivariant X g]
    apply Subtype.ext
    exact ((Matrix2.E X).translateMap_mul g _ _).symm
  · change (translateAction c g a.val.2)*P=translateAction c g (a.val.2*P)
    calc
      _ = translateAction c g a.val.2 * translateAction c g P :=
        congrArg (fun T : D => translateAction c g a.val.2 * T) (translate_evenProjection c g).symm
      _ = _ := (map_mul (translateAction c g) a.val.2 P).symm

set_option backward.isDefEq.respectTransparency true in
def cycleCorner : CornerMultiplier (cycleObject c hc) :=
  compressionCorner (Z := cycleObject c hc) (cycleLeftCLM c hc) (cycleRightCLM c hc)
    (cycleCompressionRelations c hc) (cycleLeft_norm c hc) (cycleRight_norm c hc)
    (cycleLeft_equivariant c hc) (cycleRight_equivariant c hc)

end Bost.KK.Factorization
