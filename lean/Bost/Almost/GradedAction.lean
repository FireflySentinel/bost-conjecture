module

public import Bost.KK.Graded.ModuleGrading
public import Bost.Analytic.GradedHomotopy
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace Bost.Analytic

abbrev GradingGroup := Multiplicative (ZMod 2)

def gradingGenerator : GradingGroup := Multiplicative.ofAdd 1

theorem gradingGenerator_sq : gradingGenerator * gradingGenerator = 1 := by decide

theorem gradingGenerator_ne_one : gradingGenerator ≠ 1 := by decide

theorem gradingGroup_cases (g : GradingGroup) : g = 1 ∨ g = gradingGenerator :=
  (show ∀ h : GradingGroup, h = 1 ∨ h = gradingGenerator by decide) g

variable {G B : Type*} [Group G] [NonUnitalCStarAlgebra B]
    {β : IsometricAction ℂ G B} (κ : CoefficientGrading β)

def CoefficientGrading.ringEquiv : B ≃+* B where
  toFun := κ.grade
  invFun := κ.grade
  left_inv := κ.involutive
  right_inv := κ.involutive
  map_mul' := map_mul κ.grade
  map_add' := map_add κ.grade

def CoefficientGrading.groupAction : IsometricAction ℂ GradingGroup B where
  toMonoidHom :=
    { toFun := fun g => if g = 1 then RingEquiv.refl B else κ.ringEquiv
      map_one' := by
        rw [ite_eq_left rfl]
        exact RingEquiv.ext (fun _ => rfl)
      map_mul' g h := by
        rcases gradingGroup_cases g with rfl | rfl <;>
          rcases gradingGroup_cases h with rfl | rfl <;>
          apply RingEquiv.ext <;> intro x <;>
          simp only [one_mul,mul_one,gradingGenerator_sq,ite_eq_right gradingGenerator_ne_one] <;>
          first | rfl | exact (κ.involutive x).symm }
  norm_toMonoidHom g b := by
    change ‖(if g = 1 then RingEquiv.refl B else κ.ringEquiv) b‖ = ‖b‖
    split
    · rfl
    · exact κ.norm_grade b
  smul_toMonoidHom g r b := by
    change (if g = 1 then RingEquiv.refl B else κ.ringEquiv) (r • b) =
      r • (if g = 1 then RingEquiv.refl B else κ.ringEquiv) b
    split
    · rfl
    · exact map_smul κ.grade r b

theorem CoefficientGrading.groupAction_generator (b : B) :
    κ.groupAction gradingGenerator b = κ.grade b := by
  change (if gradingGenerator = 1 then RingEquiv.refl B else κ.ringEquiv) b = κ.grade b
  exact congrArg (fun f : B ≃+* B => f b) (ite_eq_right gradingGenerator_ne_one)

instance : κ.groupAction.PreservesStar :=
  ⟨fun g b => by
    rcases gradingGroup_cases g with rfl | rfl
    · rw [IsometricAction.one_apply, IsometricAction.one_apply]
    · rw [κ.groupAction_generator, κ.groupAction_generator, map_star]⟩

variable [TopologicalSpace G] {κ} {E : EquivariantHilbertModule β}
    (j : GradedModuleData κ E)

def GradedModuleData.gradingEquiv : E.hilbert.V ≃ₗᵢ[ℂ] E.hilbert.V where
  toLinearEquiv := LinearEquiv.ofLinearMap j.grading.toLinearMap j.grading.toLinearMap
    (LinearMap.ext j.grading_square) (LinearMap.ext j.grading_square)
  norm_map' := j.grading.norm_map

abbrev GradedModuleData.groupModule : EquivariantHilbertModule κ.groupAction where
  hilbert := E.hilbert
  act g := if g = 1 then LinearIsometryEquiv.refl ℂ E.hilbert.V else j.gradingEquiv
  act_one x := by rw [ite_eq_left rfl]; rfl
  act_mul g h x := by
    rcases gradingGroup_cases g with rfl | rfl <;>
      rcases gradingGroup_cases h with rfl | rfl <;>
      simp only [one_mul,mul_one,gradingGenerator_sq,ite_eq_right gradingGenerator_ne_one] <;>
      first | rfl | exact (j.grading_square x).symm
  act_right g x b := by
    rcases gradingGroup_cases g with rfl | rfl
    · rw [ite_eq_left rfl,κ.groupAction.one_apply]
      rfl
    · rw [ite_eq_right gradingGenerator_ne_one,κ.groupAction_generator]
      exact j.grading_right x b
  act_inner g x y := by
    rcases gradingGroup_cases g with rfl | rfl
    · rw [ite_eq_left rfl,κ.groupAction.one_apply]
      rfl
    · rw [ite_eq_right gradingGenerator_ne_one,κ.groupAction_generator]
      exact j.grading_inner x y

omit [TopologicalSpace G] in
theorem GradedModuleData.groupModule_generator (x : E.hilbert.V) :
    j.groupModule.act gradingGenerator x = j.grading x := by
  change (if gradingGenerator = 1 then LinearIsometryEquiv.refl ℂ E.hilbert.V else j.gradingEquiv) x = _
  exact congrArg (fun f : E.hilbert.V ≃ₗᵢ[ℂ] E.hilbert.V => f x) (ite_eq_right gradingGenerator_ne_one)

end Bost.Analytic
