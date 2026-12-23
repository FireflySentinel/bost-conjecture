module

public import Bost.KK.Existence.RestrictionAction
public import Bost.LocallyCompact.HaarDescentCompactKernel

@[expose] public noncomputable section

namespace Bost.Analytic.EquivariantHilbertModule

open Bost.KK.Existence ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G B : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)

local notation "D" => E.hilbert.adjointable
local instance conjugationRealAlgebra : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _


theorem translate_one_generic (g : G) : E.translate g 1=1 := Subtype.ext (ContinuousLinearMap.ext (E.act_inv g))

theorem translate_star_generic (g : G) (x : D) : E.translate g (star x)=star (E.translate g x) :=
  Subtype.ext ((E.translate_isAdjoint g (E.hilbert.isAdjoint_star x)).unique (E.hilbert.isAdjoint_star (E.translate g x)))

def realConjugation (g : G) : D →⋆ₐ[ℝ] D where
  toFun := E.translate g
  map_zero' := Subtype.ext (map_zero (E.translateMap g))
  map_one' := E.translate_one_generic g
  map_add' S T := Subtype.ext (map_add (E.translateMap g) S.val T.val)
  map_mul' S T := Subtype.ext (E.translateMap_mul g S.val T.val)
  map_star' S := E.translate_star_generic g S
  commutes' r := by
    apply Subtype.ext
    change E.translateMap g ((r:𝕜) • 1)=(r:𝕜) • 1
    rw [map_smul,show E.translateMap g (1 : E.hilbert.V →L[𝕜] E.hilbert.V)=1 from congrArg Subtype.val (E.translate_one_generic g)]

theorem realConjugation_mul (g h : G) (T : D) : E.realConjugation (g*h) T=E.realConjugation g (E.realConjugation h T) := by
  apply Subtype.ext
  ext x
  simp only [realConjugation,StarAlgHom.coe_mk,EquivariantHilbertModule.translate_val,
    E.translateMap_apply,mul_inv_rev,E.act_mul]

theorem realConjugation_one (T : D) : E.realConjugation 1 T=T := by
  apply Subtype.ext
  ext x
  change E.act 1 (T.val (E.act (1:G)⁻¹ x))=T.val x
  rw [inv_one,E.act_one,E.act_one]

theorem realConjugation_inv (g : G) (T : D) : E.realConjugation g (E.realConjugation g⁻¹ T)=T := by
  rw [← E.realConjugation_mul,mul_inv_cancel,E.realConjugation_one]

end Bost.Analytic.EquivariantHilbertModule
