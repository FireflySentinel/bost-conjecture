module

public import Bost.Criterion.Haar.Unitary

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open Universal ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)

set_option backward.isDefEq.respectTransparency false

local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := 𝕜) B V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact (E)

local notation "J" => stabilizationModule (trivialV V) X

def plainTranslate (g : G) (a : K) : K :=
  ⟨(J).translate g a.val,(J).translate_mem_compact g a.property⟩

theorem plainTranslate_mul (g h : G) (a : K) :
    plainTranslate V X (g*h) a = plainTranslate V X g (plainTranslate V X h a) := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change (J).translateMap (g*h) a.val.val x = (J).translateMap g ((J).translateMap h a.val.val) x
  simp only [(J).translateMap_apply, mul_inv_rev, (J).act_mul]

theorem plainTranslate_one (a : K) : plainTranslate V X 1 a = a := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change (J).translateMap 1 a.val.val x = a.val.val x
  simp only [(J).translateMap_apply, inv_one, (J).act_one]

def plainEquiv (g : G) : K ≃+* K where
  toFun := plainTranslate V X g
  invFun := plainTranslate V X g⁻¹
  left_inv a := by rw [← plainTranslate_mul, inv_mul_cancel, plainTranslate_one]
  right_inv a := by rw [← plainTranslate_mul, mul_inv_cancel, plainTranslate_one]
  map_mul' a b := Subtype.ext (Subtype.ext ((J).translateMap_mul g a.val.val b.val.val))
  map_add' a b := Subtype.ext (Subtype.ext (map_add ((J).translateMap g) a.val.val b.val.val))

def plainAction : IsometricAction 𝕜 G (K) where
  toMonoidHom :=
    { toFun := plainEquiv V X
      map_one' := RingEquiv.ext (plainTranslate_one V X)
      map_mul' g h := RingEquiv.ext (plainTranslate_mul V X g h) }
  norm_toMonoidHom g a := (J).norm_translateMap_apply g a.val.val
  smul_toMonoidHom g r a := Subtype.ext (Subtype.ext (map_smul ((J).translateMap g) r a.val.val))

instance [IsTopologicalGroup G] : (plainAction V X).StronglyContinuous := by
  constructor
  intro a
  exact (((J).continuous_translate_compact a.property).subtype_mk _).subtype_mk _

theorem plain_apply (g : G) (a : K) (x : (M).V) :
    (plainAction V X g a).val.val x = actionCLM (trivialV V) X g
      (a.val.val (actionCLM (trivialV V) X g⁻¹ x)) := rfl

end Bost.Criterion.Haar
