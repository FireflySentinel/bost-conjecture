module

public import Bost.Analytic.Unitization

@[expose] public section

noncomputable section
open WithLp

namespace Bost.Graph

open Bost.Analytic

variable {E F : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E]
  [SMulCommClass ℂ E E] [NonUnitalNormedRing F] [NormedSpace ℂ F] [IsScalarTower ℂ F F]
  [SMulCommClass ℂ F F]

def unitMap (f : E →ₙₐ[ℂ] F) : BanachUnitization ℂ E →+* BanachUnitization ℂ F where
  toFun a := toLp 1 ⟨(ofLp a).fst, f (ofLp a).snd⟩
  map_one' := by
    apply ofLp_injective 1
    apply Unitization.ext
    · rfl
    · exact map_zero f
  map_mul' a b := by
    apply ofLp_injective 1
    apply Unitization.ext
    · rfl
    · change f ((ofLp a * ofLp b).snd) =
        ((⟨(ofLp a).fst, f (ofLp a).snd⟩ : Unitization ℂ F) *
          ⟨(ofLp b).fst, f (ofLp b).snd⟩).snd
      simp only [Unitization.snd_mul, map_add, map_mul, map_smul]
  map_zero' := by
    apply ofLp_injective 1
    apply Unitization.ext
    · rfl
    · exact map_zero f
  map_add' a b := by
    apply ofLp_injective 1
    apply Unitization.ext
    · rfl
    · exact map_add f _ _

@[simp] theorem unitMap_fst (f : E →ₙₐ[ℂ] F) (a : BanachUnitization ℂ E) :
    (ofLp (unitMap f a)).fst = (ofLp a).fst := rfl

@[simp] theorem unitMap_snd (f : E →ₙₐ[ℂ] F) (a : BanachUnitization ℂ E) :
    (ofLp (unitMap f a)).snd = f (ofLp a).snd := rfl

theorem norm_unitMap (f : E →ₙₐ[ℂ] F) (a : BanachUnitization ℂ E) :
    ‖unitMap f a‖ = ‖(ofLp a).fst‖ + ‖f (ofLp a).snd‖ := by
  rw [unitization_norm_def, unitMap_fst, unitMap_snd]

theorem unitMap_sub (f : E →ₙₐ[ℂ] F) (a b : BanachUnitization ℂ E) :
    unitMap f (a - b) = unitMap f a - unitMap f b :=
  map_sub (unitMap f) a b

theorem continuous_unitMap (f : E →ₙₐ[ℂ] F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    Continuous (unitMap f) :=
  AddMonoidHomClass.continuous_of_bound (unitMap f) 1 fun a => by
    rw [one_mul, norm_unitMap, unitization_norm_def a]
    exact add_le_add le_rfl (hf _)

end Bost.Graph
