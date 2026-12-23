module
public import Bost.KK.BottOscillatorLadder
@[expose] public section
noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap MeasureTheory Filter
namespace Bost.KK.BottOscillator
open Amenable
variable (𝕜 : Type) [RCLike 𝕜]

def derivativeHermite (α : Level) (i : Fin 8) (x : Eu 8) : ℝ :=
  Real.sqrt ((α i : ℝ)/2) * hermD (dn i α) x - Real.sqrt (((α i : ℝ)+1)/2) * hermD (up i α) x

theorem two_sqrt_half (a : ℝ) (ha : 0≤a) : 2*Real.sqrt (a/2)=Real.sqrt (2*a) := by
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  ring

theorem ladder_scalar (α : Level) (s : Occupation) (i : Fin 8) (x : Eu 8) :
    x i * hermD α x + (if i∈s then - derivativeHermite α i x else derivativeHermite α i x) =
      Real.sqrt (2*(excitation α s i : ℝ)) * hermD (ladderLevel α s i) x := by
  rw [coord_mul_hermD,derivativeHermite]
  by_cases hi : i∈s
  · simp only [ladderLevel,excitation,Pi.add_apply,occupation,ite_eq_left hi,Nat.cast_add,Nat.cast_one]
    rw [← two_sqrt_half ((α i : ℝ)+1) (by positivity)]
    ring
  · simp only [ladderLevel,excitation,Pi.add_apply,occupation,ite_eq_right hi,add_zero]
    rw [← two_sqrt_half (α i : ℝ) (by positivity)]
    ring

def Yop (i : Fin 8) : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 := matrixCLM 𝕜 (Y 𝕜 i)

theorem Yop_eq_XJ (i : Fin 8) : Yop 𝕜 i = Xop 𝕜 i * Jop 𝕜 i := by
  rw [Yop,Y_eq_XJ,map_mul,Xop,Jop]

theorem Yop_spinVector (i : Fin 8) (s : Occupation) :
    Yop 𝕜 i (spinVector 𝕜 s) = if i∈s then -Xop 𝕜 i (spinVector 𝕜 s) else Xop 𝕜 i (spinVector 𝕜 s) := by
  rw [Yop_eq_XJ]
  change Xop 𝕜 i (Jop 𝕜 i (spinVector 𝕜 s)) = _
  rw [Jop_spinVector]
  split_ifs <;> simp

theorem actualTensor_ae (α : Level) (v : SpinSpace 𝕜) (j : SpinPair) :
    ⇑(actualTensor 𝕜 α v j) =ᵐ[volume] fun x => (hermD α x : 𝕜) * v j := by
  change ⇑(v j • hermiteLp 𝕜 α) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (v j) (hermiteLp 𝕜 α),(memLp_hermite 𝕜 α).coeFn_toLp] with x h h'
  rw [h,Pi.smul_apply,hermiteLp,h',smul_eq_mul,mul_comm]

theorem coreB_ae (α : Level) (s : Occupation) (j : SpinPair) :
    ⇑(coreB 𝕜 α s j) =ᵐ[volume] fun x =>
      ∑ i : Fin 8, (((x i*hermD α x : ℝ):𝕜) * Xop 𝕜 i (spinVector 𝕜 s) j +
        ((derivativeHermite α i x : ℝ):𝕜) * Yop 𝕜 i (spinVector 𝕜 s) j) := by
  have he : coreB 𝕜 α s j = ∑ i : Fin 8, weight 𝕜 (excitation α s) i •
      actualTensor 𝕜 (ladderLevel α s i) (Xop 𝕜 i (spinVector 𝕜 s)) j := by
    simp only [coreB,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply]
  rw [he]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have hfun : (fun x : Eu 8 => ∑ i : Fin 8, (((x i*hermD α x : ℝ):𝕜) * Xop 𝕜 i (spinVector 𝕜 s) j +
      ((derivativeHermite α i x : ℝ):𝕜) * Yop 𝕜 i (spinVector 𝕜 s) j)) =
    ∑ i : Fin 8, (fun x : Eu 8 => ((x i*hermD α x : ℝ):𝕜) * Xop 𝕜 i (spinVector 𝕜 s) j +
      ((derivativeHermite α i x : ℝ):𝕜) * Yop 𝕜 i (spinVector 𝕜 s) j) := by
    funext x
    rw [Finset.sum_apply]
  rw [hfun]
  refine eventuallyEq_sum fun i _ => ?_
  filter_upwards [Lp.coeFn_smul (weight 𝕜 (excitation α s) i) (actualTensor 𝕜 (ladderLevel α s i) (Xop 𝕜 i (spinVector 𝕜 s)) j),
    actualTensor_ae 𝕜 (ladderLevel α s i) (Xop 𝕜 i (spinVector 𝕜 s)) j] with x h h'
  rw [h,Pi.smul_apply,h',smul_eq_mul,Yop_spinVector]
  have hs := congrArg (fun a : ℝ => (a:𝕜)) (ladder_scalar α s i x)
  by_cases hi : i∈s
  · rw [ite_eq_left hi] at hs ⊢
    push_cast at hs
    rw [weight,← mul_assoc,← hs]
    push_cast
    simp [PiLp.neg_apply]
    ring
  · rw [ite_eq_right hi] at hs ⊢
    push_cast at hs
    rw [weight,← mul_assoc,← hs]
    push_cast
    ring

end Bost.KK.BottOscillator
