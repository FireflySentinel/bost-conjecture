module

public import Bost.KK.BottCube
public import Bost.KK.BottProductSections
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty unitInterval

namespace Bost.KK.BottCube

open Statement Suspension

abbrev ComplexCoordinates := Fin 4 → ℂ

def complexCube : openCube 8 ≃ₜ ComplexCoordinates :=
  (homeo 8).trans ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 => ℝ)).toHomeomorph.trans
    ((Homeomorph.piCongrLeft (Y := fun _ : Fin 4 × Fin 2 => ℝ)
      (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm).trans
      (Homeomorph.piCurry.trans (Homeomorph.piCongrRight
        (fun _ => Homeomorph.finTwoArrow.trans Complex.equivRealProdCLM.symm.toHomeomorph)))))

def flipLinear (s : ℂ) (z : ComplexCoordinates × ComplexCoordinates) :
    ComplexCoordinates × ComplexCoordinates :=
  (fun i => (z.1 i + z.2 i + s * (z.1 i - z.2 i))/2,
    fun i => (z.1 i + z.2 i - s * (z.1 i - z.2 i))/2)

theorem flipLinear_comp (r s : ℂ) (z : ComplexCoordinates × ComplexCoordinates) :
    flipLinear r (flipLinear s z) = flipLinear (r*s) z := by
  apply Prod.ext <;> funext i <;> simp only [flipLinear] <;> ring

theorem flipLinear_one (z : ComplexCoordinates × ComplexCoordinates) :
    flipLinear 1 z = z := by
  apply Prod.ext <;> funext i <;> simp only [flipLinear] <;> ring

theorem flipLinear_neg_one (z : ComplexCoordinates × ComplexCoordinates) :
    flipLinear (-1) z = z.swap := by
  apply Prod.ext <;> funext i <;> simp only [flipLinear,Prod.swap] <;> ring

theorem continuous_flipLinear :
    Continuous fun z : ℂ × (ComplexCoordinates × ComplexCoordinates) => flipLinear z.1 z.2 := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    have h₁ : Continuous fun z : ℂ × (ComplexCoordinates × ComplexCoordinates) => z.2.1 i :=
      (_root_.continuous_apply i).comp (continuous_fst.comp continuous_snd)
    have h₂ : Continuous fun z : ℂ × (ComplexCoordinates × ComplexCoordinates) => z.2.2 i :=
      (_root_.continuous_apply i).comp (continuous_snd.comp continuous_snd)
    exact ((h₁.add h₂).add (continuous_fst.mul (h₁.sub h₂))).div_const 2
  · apply continuous_pi
    intro i
    have h₁ : Continuous fun z : ℂ × (ComplexCoordinates × ComplexCoordinates) => z.2.1 i :=
      (_root_.continuous_apply i).comp (continuous_fst.comp continuous_snd)
    have h₂ : Continuous fun z : ℂ × (ComplexCoordinates × ComplexCoordinates) => z.2.2 i :=
      (_root_.continuous_apply i).comp (continuous_snd.comp continuous_snd)
    exact ((h₁.add h₂).sub (continuous_fst.mul (h₁.sub h₂))).div_const 2

def phase (t : ℝ) : ℂ := Complex.exp ((Real.pi * t : ℝ) * Complex.I)

theorem continuous_phase : Continuous phase :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

theorem phase_neg (t : ℝ) : phase (-t) * phase t = 1 := by
  rw [phase,phase,← Complex.exp_add]
  rw [show ((Real.pi * (-t) : ℝ):ℂ) * Complex.I + ((Real.pi*t:ℝ):ℂ) * Complex.I = 0 by
    push_cast
    ring,Complex.exp_zero]

theorem phase_zero : phase 0 = 1 := by simp [phase]
theorem phase_one : phase 1 = -1 := by simp [phase]

def timeFlip : I × (ComplexCoordinates × ComplexCoordinates) ≃ₜ
    I × (ComplexCoordinates × ComplexCoordinates) where
  toFun z := (z.1,flipLinear (phase z.1.val) z.2)
  invFun z := (z.1,flipLinear (phase (-z.1.val)) z.2)
  left_inv z := Prod.ext rfl (by
    change flipLinear (phase (-z.1.val)) (flipLinear (phase z.1.val) z.2) = z.2
    rw [flipLinear_comp,phase_neg,flipLinear_one])
  right_inv z := Prod.ext rfl (by
    change flipLinear (phase z.1.val) (flipLinear (phase (-z.1.val)) z.2) = z.2
    rw [flipLinear_comp,mul_comm,phase_neg,flipLinear_one])
  continuous_toFun := continuous_fst.prodMk
    (continuous_flipLinear.comp ((continuous_phase.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (continuous_flipLinear.comp ((continuous_phase.comp (continuous_subtype_val.comp continuous_fst).neg).prodMk continuous_snd))

def cubeFlipHomeo : I × (openCube 8 × openCube 8) ≃ₜ I × (openCube 8 × openCube 8) :=
  let h := (Homeomorph.refl I).prodCongr (complexCube.prodCongr complexCube)
  h.trans (timeFlip.trans h.symm)

def cubeFlip (t : I) (z : openCube 8 × openCube 8) : openCube 8 × openCube 8 :=
  (cubeFlipHomeo (t,z)).2

theorem cubeFlip_zero (z : openCube 8 × openCube 8) : cubeFlip 0 z = z := by
  change (complexCube.prodCongr complexCube).symm
    (flipLinear (phase (0:ℝ)) ((complexCube.prodCongr complexCube) z)) = z
  rw [phase_zero,flipLinear_one,Homeomorph.symm_apply_apply]

theorem cubeFlip_one (z : openCube 8 × openCube 8) : cubeFlip 1 z = z.swap := by
  change (complexCube.prodCongr complexCube).symm
    (flipLinear (phase (1:ℝ)) ((complexCube.prodCongr complexCube) z)) = z.swap
  rw [phase_one,flipLinear_neg_one]
  apply Prod.ext
  · exact complexCube.symm_apply_apply z.2
  · exact complexCube.symm_apply_apply z.1

theorem continuous_cubeFlip :
    Continuous fun z : I × (openCube 8 × openCube 8) => cubeFlip z.1 z.2 :=
  continuous_snd.comp cubeFlipHomeo.continuous

theorem proper_cubeFlip :
    IsProperMap fun z : I × (openCube 8 × openCube 8) => cubeFlip z.1 z.2 :=
  isProperMap_snd_of_compactSpace.comp cubeFlipHomeo.isProperMap

variable {V : Type*} [NormedAddCommGroup V]

def flipSection (f : C₀(openCube 8 × openCube 8,V)) :
    C₀(I × (openCube 8 × openCube 8),V) :=
  f.comp ⟨⟨fun z => cubeFlip z.1 z.2,continuous_cubeFlip⟩,
    (isProperMap_iff_tendsto_cocompact.mp proper_cubeFlip).2⟩

def flipPath (f : C₀(openCube 8 × openCube 8,V)) :
    C(I,C₀(openCube 8 × openCube 8,V)) :=
  (curryC0 (flipSection f)).toContinuousMap

end Bost.KK.BottCube
