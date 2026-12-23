module

public import Bost.KK.Category
public import Bost.KK.RealCStar.Adjointable
public import Bost.KK.Uniqueness.SelfAdjoint
public import Bost.LocallyCompact.CompactMultiplierContinuity

@[expose] public noncomputable section

open TopologicalSpace ContinuousLinearMap

namespace Bost.Criterion.Universal

open Analytic Statement KK RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action)


set_option backward.isDefEq.respectTransparency false

local instance : NormedAlgebra ℝ (↥(E.hilbert.adjointable)) := NormedAlgebra.restrictScalars ℝ 𝕜 _

def compact : NonUnitalStarSubalgebra 𝕜 ↥(E.hilbert.adjointable) where
  carrier := {T | T.val ∈ E.hilbert.compactOperators}
  add_mem' hT hS := E.hilbert.compactOperators.add_mem hT hS
  zero_mem' := E.hilbert.compactOperators.zero_mem
  mul_mem' {T _} _ hS := E.hilbert.adjointable_mul_mem_compact T hS
  smul_mem' r _ hT := E.hilbert.compactOperators.smul_mem r hT
  star_mem' hT := KK.Uniqueness.star_val_mem_compact E.hilbert hT

instance : CompleteSpace (compact E) :=
  (E.hilbert.isClosed_compactOperators.preimage continuous_subtype_val).completeSpace_coe

instance : CStarRing (compact E) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le (x.val : ↥(E.hilbert.adjointable))

instance compactRealNormedSpace : NormedSpace ℝ (compact E) := NormedSpace.restrictScalars ℝ 𝕜 _

instance compactRealTower : IsScalarTower ℝ 𝕜 (compact E) :=
  ⟨fun r s x => Subtype.ext (by
    change (r • s) • x.val = r • (s • x.val)
    have hr : r • s = (r : 𝕜) * s := RCLike.real_smul_eq_coe_mul r s
    rw [hr]
    change ((r : 𝕜) * s) • x.val = (r : 𝕜) • (s • x.val)
    exact mul_smul _ _ _)⟩

instance : IsScalarTower ℝ (compact E) (compact E) :=
  ⟨fun r x y => Subtype.ext (smul_mul_assoc r x.val y.val)⟩

instance : SMulCommClass ℝ (compact E) (compact E) :=
  ⟨fun r x y => Subtype.ext (smul_comm r x.val y.val)⟩

section Ideal

variable {D : Type*} [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D]
  [StarModule 𝕜 D] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [CompleteSpace D]
  (S : NonUnitalStarSubalgebra 𝕜 D) [CompleteSpace S]

omit [CStarRing D] [StarModule 𝕜 D] [CompleteSpace D] [CompleteSpace ↥S] in
theorem ideal_isCStar (hS : ∀ x ∈ S, ∀ y : D, x*y ∈ S) (hD : IsCStar 𝕜 D) : IsCStar 𝕜 S := by
  rw [isCStar_iff_quasi]
  intro a
  obtain ⟨y,h₁,h₂⟩ := (isCStar_iff_quasi.mp hD) a.val
  have ha₁ : star a.val ∈ S := S.star_mem' a.property
  have ha : star a.val * a.val ∈ S := S.mul_mem ha₁ a.property
  have h : y ∈ S := by
    have hy : y = -(star a.val * a.val + star a.val * a.val * y) := by
      rw [eq_neg_iff_add_eq_zero]
      simpa only [add_assoc] using h₁
    rw [hy]
    exact S.neg_mem (S.add_mem ha (hS _ ha y))
  exact ⟨⟨y,h⟩,Subtype.ext h₁,Subtype.ext h₂⟩

end Ideal

theorem compact_isCStar : IsCStar 𝕜 (compact E) := by
  let : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
  apply ideal_isCStar (compact E)
  · intro x hx y
    exact E.hilbert.mul_adjointable_mem_compact y hx
  · exact adjointable_isCStar E.hilbert

def compactTranslate (g : G) (T : compact E) : compact E :=
  ⟨E.translate g T.val,E.translate_mem_compact g T.property⟩

theorem compactTranslate_mul (g h : G) (T : compact E) :
    compactTranslate E (g*h) T = compactTranslate E g (compactTranslate E h T) := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change E.translateMap (g*h) T.val.val x = E.translateMap g (E.translateMap h T.val.val) x
  simp only [E.translateMap_apply, mul_inv_rev, E.act_mul]

theorem compactTranslate_one (T : compact E) : compactTranslate E 1 T = T := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change E.translateMap 1 T.val.val x = T.val.val x
  simp only [E.translateMap_apply, inv_one, E.act_one]

def compactTranslateEquiv (g : G) : compact E ≃+* compact E where
  toFun := compactTranslate E g
  invFun := compactTranslate E g⁻¹
  left_inv T := by rw [← compactTranslate_mul, inv_mul_cancel, compactTranslate_one]
  right_inv T := by rw [← compactTranslate_mul, mul_inv_cancel, compactTranslate_one]
  map_mul' T S := Subtype.ext (Subtype.ext (E.translateMap_mul g T.val.val S.val.val))
  map_add' T S := Subtype.ext (Subtype.ext (map_add (E.translateMap g) T.val.val S.val.val))

def compactAction : IsometricAction 𝕜 G (compact E) where
  toMonoidHom :=
    { toFun := compactTranslateEquiv E
      map_one' := RingEquiv.ext (compactTranslate_one E)
      map_mul' g h := RingEquiv.ext (compactTranslate_mul E g h) }
  norm_toMonoidHom g T := E.norm_translateMap_apply g T.val.val
  smul_toMonoidHom g r T := Subtype.ext (Subtype.ext (map_smul (E.translateMap g) r T.val.val))

instance : (compactAction E).PreservesStar where
  map_star g T := Subtype.ext (Subtype.ext ((E.translate_isAdjoint g (E.hilbert.isAdjoint_star T.val)).unique
    (E.hilbert.isAdjoint_star (E.translate g T.val))))

instance [E.StronglyContinuous] : (compactAction E).StronglyContinuous := by
  constructor
  intro T
  exact ((E.continuous_translate_compact T.property).subtype_mk _).subtype_mk _

theorem compactSeparable [SeparableSpace E.hilbert.V] : SeparableSpace (compact E) := by
  have hr : Continuous fun p : E.hilbert.V × E.hilbert.V => E.hilbert.adjointableRankOne p.1 p.2 := by
    let F := ContinuousLinearMap.compL 𝕜 E.hilbert.V X.alg.carrier E.hilbert.V
    have h : Continuous fun p : E.hilbert.V × E.hilbert.V => (E.hilbert.right.flip p.1).comp (E.hilbert.innerCLM p.2) :=
      (F.continuous.comp (E.hilbert.right.flip.continuous.comp continuous_fst)).clm_apply
        (E.hilbert.pairingCLM.continuous.comp continuous_snd)
    exact h.subtype_mk fun p => (E.hilbert.adjointableRankOne p.1 p.2).property
  have hs := (isSeparable_range hr).span (R := 𝕜) |>.closure
  have hK : IsSeparable (compact E : Set ↥(E.hilbert.adjointable)) := by
    refine hs.mono ?_
    intro T hT
    exact (E.hilbert.mem_closure_adjointableRankOne T).mpr hT
  exact hK.separableSpace

abbrev compactObj [E.StronglyContinuous] [SeparableSpace E.hilbert.V] : Obj.{u} 𝕜 G where
  alg := { carrier := compact E, action := compactAction E }
  admissible := ⟨inferInstance,compact_isCStar E,compactSeparable E⟩
  continuous := inferInstance

end Bost.Criterion.Universal
