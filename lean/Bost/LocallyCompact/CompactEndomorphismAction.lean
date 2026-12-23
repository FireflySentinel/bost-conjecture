module

public import Bost.Analytic.KasparovCompactIdeal
public import Bost.Analytic.CrossedInvolution
public import Bost.LocallyCompact.HaarDescentCompactKernel
public import Mathlib.Algebra.Ring.Aut

@[expose] public section

noncomputable section
open ContinuousLinearMap


namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [NonUnitalCStarAlgebra B]
    {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β)

abbrev compactEndomorphismSubalgebra := E.hilbert.compactClosedStarIdeal.idealStarAlgebra

def CompactEndomorphismAlgebra : Type _ := ↥E.compactEndomorphismSubalgebra

instance : NonUnitalCStarAlgebra E.CompactEndomorphismAlgebra :=
  OAI.Pureness.ClosedStarIdeal.idealStarAlgebraCStar E.hilbert.compactClosedStarIdeal

def compactEndomorphism (T : E.CompactEndomorphismAlgebra) : E.hilbert.adjointable :=
  (show ↥E.compactEndomorphismSubalgebra from T).val

theorem compactEndomorphism_mem (T : E.CompactEndomorphismAlgebra) :
    (E.compactEndomorphism T).val ∈ E.hilbert.compactOperators :=
  (E.hilbert.mem_compactIdeal _).mp (show ↥E.compactEndomorphismSubalgebra from T).property

def mkCompactEndomorphism (T : E.hilbert.adjointable) (hT : T.val ∈ E.hilbert.compactOperators) :
    E.CompactEndomorphismAlgebra :=
  (⟨T, (E.hilbert.mem_compactIdeal _).mpr hT⟩ : ↥E.compactEndomorphismSubalgebra)

theorem compactEndomorphism_injective : Function.Injective E.compactEndomorphism := by
  intro T S h
  change (show ↥E.compactEndomorphismSubalgebra from T) = (show ↥E.compactEndomorphismSubalgebra from S)
  exact Subtype.ext h

def compactTranslate (g : G) (T : E.CompactEndomorphismAlgebra) : E.CompactEndomorphismAlgebra :=
  E.mkCompactEndomorphism (E.translate g (E.compactEndomorphism T))
    (E.translate_mem_compact g (E.compactEndomorphism_mem T))

@[simp] theorem compactTranslate_val (g : G) (T : E.CompactEndomorphismAlgebra) :
    (E.compactEndomorphism (E.compactTranslate g T)).val = E.translateMap g (E.compactEndomorphism T).val := rfl

theorem compactTranslate_mul (g h : G) (T : E.CompactEndomorphismAlgebra) :
    E.compactTranslate (g*h) T = E.compactTranslate g (E.compactTranslate h T) := by
  apply E.compactEndomorphism_injective
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  simp only [compactTranslate_val, E.translateMap_apply, mul_inv_rev, E.act_mul]

theorem compactTranslate_one (T : E.CompactEndomorphismAlgebra) : E.compactTranslate 1 T = T := by
  apply E.compactEndomorphism_injective
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  simp only [compactTranslate_val, E.translateMap_apply, inv_one, E.act_one]

def compactTranslateEquiv (g : G) : E.CompactEndomorphismAlgebra ≃+* E.CompactEndomorphismAlgebra where
  toFun := E.compactTranslate g
  invFun := E.compactTranslate g⁻¹
  left_inv T := by rw [← E.compactTranslate_mul, inv_mul_cancel, E.compactTranslate_one]
  right_inv T := by rw [← E.compactTranslate_mul, mul_inv_cancel, E.compactTranslate_one]
  map_mul' T S := E.compactEndomorphism_injective
    (Subtype.ext (E.translateMap_mul g (E.compactEndomorphism T).val (E.compactEndomorphism S).val))
  map_add' T S := E.compactEndomorphism_injective
    (Subtype.ext (map_add (E.translateMap g) (E.compactEndomorphism T).val (E.compactEndomorphism S).val))

local instance : Group (RingAut E.CompactEndomorphismAlgebra) := RingAut.instGroup _

def compactTranslateHom : G →* RingAut E.CompactEndomorphismAlgebra where
  toFun := E.compactTranslateEquiv
  map_one' := RingEquiv.ext E.compactTranslate_one
  map_mul' g h := RingEquiv.ext (E.compactTranslate_mul g h)

def compactAction : IsometricAction ℂ G E.CompactEndomorphismAlgebra where
  toMonoidHom := E.compactTranslateHom
  norm_toMonoidHom g T := E.norm_translateMap_apply g (E.compactEndomorphism T).val
  smul_toMonoidHom g r T := E.compactEndomorphism_injective
    (Subtype.ext (map_smul (E.translateMap g) r (E.compactEndomorphism T).val))

theorem compactAction_val (g : G) (T : E.CompactEndomorphismAlgebra) :
    (E.compactEndomorphism (E.compactAction g T)).val = E.translateMap g (E.compactEndomorphism T).val := rfl

theorem compactAction_star (g : G) (T : E.CompactEndomorphismAlgebra) :
    E.compactAction g (star T) = star (E.compactAction g T) := by
  apply E.compactEndomorphism_injective
  apply Subtype.ext
  exact (E.translate_isAdjoint g (E.hilbert.isAdjoint_star (E.compactEndomorphism T))).unique
    (E.hilbert.isAdjoint_star (E.translate g (E.compactEndomorphism T)))

instance : E.compactAction.PreservesStar := ⟨E.compactAction_star⟩

variable [TopologicalSpace G] [E.StronglyContinuous]

instance : E.compactAction.StronglyContinuous := by
  constructor
  intro T
  exact ((E.continuous_translate_compact (E.compactEndomorphism_mem T)).subtype_mk _).subtype_mk _

end Bost.Analytic.EquivariantHilbertModule
