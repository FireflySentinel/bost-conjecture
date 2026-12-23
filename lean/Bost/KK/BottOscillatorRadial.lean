module
public import Bost.KK.BottOscillatorPointwise
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section
noncomputable section
open scoped InnerProductSpace ENNReal Kronecker
open ContinuousLinearMap

namespace Bost.KK.BottOscillator
open Amenable BottClifford BottMatrix
variable (𝕜 : Type) [RCLike 𝕜]

def rho (x : Eu 8) : ℝ := Real.sqrt (1+‖x‖^2)

theorem rho_pos (x : Eu 8) : 0<rho x := Real.sqrt_pos.2 (by positivity)

theorem rho_one_le (x : Eu 8) : 1≤rho x := by
  have h := Real.sq_sqrt (show 0≤1+‖x‖^2 by positivity)
  unfold rho
  nlinarith [Real.sqrt_nonneg (1+‖x‖^2),sq_nonneg ‖x‖]

theorem coord_le_rho (x : Eu 8) (i : Fin 8) : |x i|≤rho x := by
  have h : |x i|≤‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have h' : ‖x‖≤rho x := by
    have he := Real.sq_sqrt (show 0≤1+‖x‖^2 by positivity)
    unfold rho
    nlinarith [norm_nonneg x,Real.sqrt_nonneg (1+‖x‖^2)]
  exact h.trans h'

def radialCoeff (x : Eu 8) (j : Fin 8) : ℝ := x j/rho x

def radialDerivative (x : Eu 8) (i j : Fin 8) : ℝ := (if i=j then 1 else 0)/rho x-x j*x i/(rho x)^3

theorem radialCoeff_bound (x : Eu 8) (j : Fin 8) : |radialCoeff x j|≤1 := by
  rw [radialCoeff,abs_div,abs_of_pos (rho_pos x),div_le_one (rho_pos x)]
  exact coord_le_rho x j

theorem radialDerivative_bound (x : Eu 8) (i j : Fin 8) : |radialDerivative x i j|≤2 := by
  have hp := rho_pos x
  have h₁ : |(if i=j then (1:ℝ) else 0)|≤1 := by split_ifs <;> norm_num
  have h₂ : |x j| * |x i|≤(rho x)^2 := by
    rw [pow_two]
    exact mul_le_mul (coord_le_rho x j) (coord_le_rho x i) (abs_nonneg _) hp.le
  calc
    _ ≤ |(if i=j then (1:ℝ) else 0)/rho x| + |x j*x i/(rho x)^3| := abs_sub _ _
    _ ≤ 1/rho x + (rho x)^2/(rho x)^3 := by
      rw [abs_div,abs_div,abs_of_pos hp,abs_of_pos (pow_pos hp 3),abs_mul]
      exact add_le_add (div_le_div_of_nonneg_right h₁ hp.le) (div_le_div_of_nonneg_right h₂ (by positivity))
    _ = 2/rho x := by field_simp; ring
    _ ≤ 2 := (div_le_iff₀ hp).2 (by linarith [rho_one_le x])

theorem hasLineDerivAt_radialCoeff (x : Eu 8) (i j : Fin 8) :
    HasLineDerivAt ℝ (fun x => radialCoeff x j) (radialDerivative x i j) x (EuclideanSpace.single i 1) := by
  unfold HasLineDerivAt
  have hcoord : HasDerivAt (fun t : ℝ => (x+t • EuclideanSpace.single i (1:ℝ)) j) (if i=j then 1 else 0) 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).mul_const ((EuclideanSpace.single i (1:ℝ)) j)).const_add (x j)
    convert h using 1 <;> simp [eq_comm]
  have hline : HasDerivAt (fun t : ℝ => x+t • EuclideanSpace.single i (1:ℝ)) (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (EuclideanSpace.single i (1:ℝ))).const_add x
  have hn := hline.norm_sq
  have hn' : HasDerivAt (fun t : ℝ => 1+‖x+t • EuclideanSpace.single i (1:ℝ)‖^2) (2*x i) 0 := by
    convert hn.const_add 1 using 1
    simp [EuclideanSpace.inner_single_right]
  have hs := hn'.sqrt (by simp; positivity)
  have hs' : HasDerivAt (fun t : ℝ => rho (x+t • EuclideanSpace.single i (1:ℝ))) (x i/rho x) 0 := by
    convert hs using 1
    · rfl
    · simp only [zero_smul,add_zero]
      change x i/rho x = 2*x i/(2*rho x)
      field_simp [ne_of_gt (rho_pos x)]
  have hd := hcoord.div hs' (by simpa using (rho_pos x).ne')
  change HasDerivAt (fun t : ℝ => ((x+t • EuclideanSpace.single i (1:ℝ) : Eu 8) j) / rho (x+t • EuclideanSpace.single i 1)) (radialDerivative x i j) 0
  convert hd using 1
  simp only [zero_smul,add_zero,radialDerivative]
  field_simp [ne_of_gt (rho_pos x)]

theorem continuous_radialCoeff (j : Fin 8) : Continuous (fun x : Eu 8 => radialCoeff x j) := by
  exact (continuous_coord j).div (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))) (fun x => (rho_pos x).ne')

theorem continuous_radialDerivative (i j : Fin 8) : Continuous (fun x : Eu 8 => radialDerivative x i j) := by
  unfold radialDerivative rho
  apply Continuous.sub
  · exact continuous_const.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))) (fun x => (rho_pos x).ne')
  · exact ((continuous_coord j).mul (continuous_coord i)).div ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).pow 3) (fun x => pow_ne_zero _ (rho_pos x).ne')

end Bost.KK.BottOscillator

namespace Bost.KK.BottOscillator
open Amenable BottClifford BottMatrix
variable (𝕜 : Type) [RCLike 𝕜]

theorem Jop_norm (i : Fin 8) (v : SpinSpace 𝕜) : ‖Jop 𝕜 i v‖=‖v‖ := by
  have h := Jop_selfAdjoint 𝕜 i v (Jop 𝕜 i v)
  have hsq : Jop 𝕜 i * Jop 𝕜 i = 1 := by rw [Jop,← map_mul (matrixCLM 𝕜),J_square,map_one]
  have hsq' : Jop 𝕜 i (Jop 𝕜 i v)=v := congrArg (fun T : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 => T v) hsq
  rw [hsq',inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (RCLike.ofReal_injective (by push_cast; exact h))

theorem Yop_norm (i : Fin 8) (v : SpinSpace 𝕜) : ‖Yop 𝕜 i v‖=‖v‖ := by
  rw [Yop_eq_XJ]
  change ‖Xop 𝕜 i (Jop 𝕜 i v)‖=‖v‖
  rw [Xop_norm,Jop_norm]

theorem Y_star (i : Fin 8) : star (Y 𝕜 i)=-(Y 𝕜 i) := by
  rw [Y_eq_XJ,star_mul,J_star,X_star,J_X_same]

theorem Yop_inner (i : Fin 8) (v w : SpinSpace 𝕜) :
    ⟪Yop 𝕜 i v,w⟫_𝕜 = -⟪v,Yop 𝕜 i w⟫_𝕜 := by
  have he : star (Yop 𝕜 i)=-(Yop 𝕜 i) := by rw [Yop,← map_star (matrixCLM 𝕜),Y_star,map_neg]
  have h := adjoint_inner_left (Yop 𝕜 i) w v
  rw [← star_eq_adjoint,he,neg_apply,inner_neg_left] at h
  exact neg_eq_iff_eq_neg.mp h

theorem Y_X (i j : Fin 8) : Y 𝕜 i * X 𝕜 j=-(X 𝕜 j * Y 𝕜 i) := by
  rw [Y,X,neg_mul,mul_neg,neg_neg,kron_mul,kron_mul,mul_one,one_mul,parity_C,kron_neg_right,neg_neg]

theorem Yop_Xop (i j : Fin 8) (v : SpinSpace 𝕜) : Yop 𝕜 i (Xop 𝕜 j v)=-Xop 𝕜 j (Yop 𝕜 i v) := by
  have h := congrArg (matrixCLM 𝕜) (Y_X 𝕜 i j)
  simp only [map_mul,map_neg] at h
  exact congrArg (fun T : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 => T v) h

def potential (x : Eu 8) (v : SpinSpace 𝕜) : SpinSpace 𝕜 := ∑ j : Fin 8, (x j:ℝ) • Xop 𝕜 j v

def radialP (x : Eu 8) (v : SpinSpace 𝕜) : SpinSpace 𝕜 := ∑ j : Fin 8, radialCoeff x j • Xop 𝕜 j v

def radialDP (x : Eu 8) (i : Fin 8) (v : SpinSpace 𝕜) : SpinSpace 𝕜 := ∑ j : Fin 8, radialDerivative x i j • Xop 𝕜 j v

theorem radialP_eq (x : Eu 8) (v : SpinSpace 𝕜) : radialP 𝕜 x v = (rho x)⁻¹ • potential 𝕜 x v := by
  rw [radialP,potential,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [radialCoeff,div_eq_mul_inv,mul_comm,smul_smul]

theorem radialP_norm (x : Eu 8) (v : SpinSpace 𝕜) : ‖radialP 𝕜 x v‖≤8*‖v‖ := by
  unfold radialP
  calc
    _ ≤ ∑ j : Fin 8, ‖radialCoeff x j • Xop 𝕜 j v‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 8, ‖v‖ := Finset.sum_le_sum fun j _ => by
      rw [norm_smul,Real.norm_eq_abs,Xop_norm]
      exact (mul_le_mul_of_nonneg_right (radialCoeff_bound x j) (norm_nonneg _)).trans_eq (one_mul _)
    _ = _ := by simp

theorem radialDP_norm (x : Eu 8) (i : Fin 8) (v : SpinSpace 𝕜) : ‖radialDP 𝕜 x i v‖≤16*‖v‖ := by
  unfold radialDP
  calc
    _ ≤ ∑ j : Fin 8, ‖radialDerivative x i j • Xop 𝕜 j v‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 8, 2*‖v‖ := Finset.sum_le_sum fun j _ => by
      rw [norm_smul,Real.norm_eq_abs,Xop_norm]
      exact mul_le_mul_of_nonneg_right (radialDerivative_bound x i j) (norm_nonneg _)
    _ = _ := by simp; ring

theorem radialP_selfAdjoint (x : Eu 8) (v w : SpinSpace 𝕜) : ⟪radialP 𝕜 x v,w⟫_𝕜=⟪v,radialP 𝕜 x w⟫_𝕜 := by
  simp only [radialP,sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),RCLike.real_smul_eq_coe_smul (K:=𝕜),inner_smul_left,inner_smul_right,RCLike.conj_ofReal,Xop_selfAdjoint]

theorem Yop_radialP (x : Eu 8) (i : Fin 8) (v : SpinSpace 𝕜) :
    Yop 𝕜 i (radialP 𝕜 x v)=-radialP 𝕜 x (Yop 𝕜 i v) := by
  simp only [radialP,map_sum,map_smul_of_tower,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Yop_Xop,smul_neg]

theorem radialP_potential_nonneg (x : Eu 8) (v : SpinSpace 𝕜) : 0≤RCLike.re ⟪potential 𝕜 x v,radialP 𝕜 x v⟫_𝕜 := by
  rw [radialP_eq,RCLike.real_smul_eq_coe_smul (K:=𝕜),inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp only [← RCLike.ofReal_pow,← RCLike.ofReal_mul,RCLike.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr (rho_pos x).le) (sq_nonneg _)

end Bost.KK.BottOscillator
