module

public import Bost.KK.SuspensionAlgebra
public import Bost.Analytic.C0OpenClosed

@[expose] public noncomputable section

open Filter Set Topology Bost.Statement
open scoped ZeroAtInfty unitInterval BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.OddSuspension

def cubeCosine (x : Fin 1 → I) : ℝ :=
  Real.sqrt (4*(x 0:ℝ)*(1-(x 0:ℝ)))

def cubeSine (x : Fin 1 → I) : ℝ := 2*(x 0:ℝ)-1

theorem continuous_cubeCosine : Continuous cubeCosine := by unfold cubeCosine; fun_prop

theorem continuous_cubeSine : Continuous cubeSine := by unfold cubeSine; fun_prop

theorem cubeCosine_nonneg (x : Fin 1 → I) : 0 ≤ cubeCosine x := Real.sqrt_nonneg _

theorem cubeCosine_sq (x : Fin 1 → I) :
    (cubeCosine x)^2 = 4*(x 0:ℝ)*(1-(x 0:ℝ)) :=
  Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (x 0).property.1)
    (sub_nonneg.mpr (x 0).property.2))

theorem cubeWeights_identity (x : Fin 1 → I) :
    (cubeCosine x)^2+(cubeSine x)^2=1 := by
  rw [cubeCosine_sq,cubeSine]
  ring

theorem norm_cubeCosine_le (x : Fin 1 → I) : ‖cubeCosine x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (cubeCosine_nonneg x)]
  apply (sq_le_sq₀ (cubeCosine_nonneg x) zero_le_one).mp
  nlinarith [cubeWeights_identity x,sq_nonneg (cubeSine x)]

theorem norm_cubeSine_le (x : Fin 1 → I) : ‖cubeSine x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le]
  unfold cubeSine
  constructor <;> linarith [(x 0).property.1,(x 0).property.2]

theorem cubeCosine_boundary (x : Fin 1 → I) (hx : x ∉ openCube 1) : cubeCosine x=0 := by
  have h : x ∈ Cube.boundary (Fin 1) := by simpa [openCube] using hx
  obtain ⟨i,hi⟩ := h
  have he : i=0 := Subsingleton.elim _ _
  subst i
  cases hi with
  | inl h₀ =>
    have hr : (x 0:ℝ)=0 := congrArg Subtype.val h₀
    rw [cubeCosine,hr,mul_zero,zero_mul,Real.sqrt_zero]
  | inr h₁ =>
    have hr : (x 0:ℝ)=1 := congrArg Subtype.val h₁
    rw [cubeCosine,hr,sub_self,mul_zero,Real.sqrt_zero]

def cosineOnCube : C₀(Fin 1 → I,ℂ) :=
  ⟨⟨fun x => (cubeCosine x:ℂ),Complex.continuous_ofReal.comp continuous_cubeCosine⟩,
    (HasCompactSupport.of_compactSpace _).is_zero_at_infty⟩

def cosineWeight : C₀(openCube 1,ℂ) :=
  Bost.Analytic.restrictSupportedC0 cosineOnCube fun x hx =>
    Complex.ofReal_eq_zero.mpr (cubeCosine_boundary x hx)

def sineWeight : openCube 1 →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (cubeSine x.val:ℂ))
    (Complex.continuous_ofReal.comp (continuous_cubeSine.comp continuous_subtype_val)) 1
    (fun x => by rw [Complex.norm_real]; exact norm_cubeSine_le x.val)

theorem cosineWeight_apply (t : openCube 1) : cosineWeight t=(cubeCosine t.val:ℂ) := rfl

theorem sineWeight_apply (t : openCube 1) : sineWeight t=(cubeSine t.val:ℂ) := rfl

theorem norm_cosineWeight_le (t : openCube 1) : ‖cosineWeight t‖ ≤ 1 := by
  rw [cosineWeight_apply,Complex.norm_real]
  exact norm_cubeCosine_le t.val

theorem weightIdentity (t : openCube 1) : cosineWeight t^2+sineWeight t^2=1 := by
  rw [cosineWeight_apply,sineWeight_apply,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add,
    cubeWeights_identity,Complex.ofReal_one]

theorem cosineWeight_real (t : openCube 1) : star (cosineWeight t)=cosineWeight t := by
  rw [cosineWeight_apply]
  exact Complex.conj_ofReal _

theorem sineWeight_real (t : openCube 1) : star (sineWeight t)=sineWeight t := by
  rw [sineWeight_apply]
  exact Complex.conj_ofReal _

end Bost.Amenable.HigsonKasparov.OddSuspension
