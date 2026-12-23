module

public import Bost.KK.Existence.Cx
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public noncomputable section

open scoped InnerProductSpace
open Complex ContinuousLinearMap

namespace Bost.Criterion.Haar.RealHilbertComplexification

open KK.Existence Cx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def cinner (x y : Cx H) : ℂ :=
  ⟨⟪fst x,fst y⟫_ℝ + ⟪snd x,snd y⟫_ℝ, ⟪fst x,snd y⟫_ℝ - ⟪snd x,fst y⟫_ℝ⟩

@[simp] theorem cinner_re (x y : Cx H) : (cinner x y).re = ⟪fst x,fst y⟫_ℝ + ⟪snd x,snd y⟫_ℝ := rfl
@[simp] theorem cinner_im (x y : Cx H) : (cinner x y).im = ⟪fst x,snd y⟫_ℝ - ⟪snd x,fst y⟫_ℝ := rfl

@[instance_reducible] def core : InnerProductSpace.Core ℂ (Cx H) where
  inner := cinner
  conj_inner_symm x y := by
    apply Complex.ext
    · simp only [Complex.conj_re,cinner_re]
      rw [real_inner_comm (fst x) (fst y), real_inner_comm (snd x) (snd y)]
    · simp only [Complex.conj_im,cinner_im]
      rw [real_inner_comm (fst x) (snd y), real_inner_comm (snd x) (fst y)]
      ring
  re_inner_nonneg x := by
    change 0 ≤ ⟪fst x,fst x⟫_ℝ + ⟪snd x,snd x⟫_ℝ
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    positivity
  add_left x y z := by
    apply Complex.ext <;> simp only [cinner_re,cinner_im,Cx.fst_add,Cx.snd_add,inner_add_left,Complex.add_re,Complex.add_im] <;> ring
  smul_left x y r := by
    apply Complex.ext <;> simp only [cinner_re,cinner_im,Cx.fst_smul,Cx.snd_smul,inner_add_left,inner_sub_left,
      real_inner_smul_left,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;> ring
  definite x h := by
    have he := congrArg Complex.re h
    simp only [cinner_re,Complex.zero_re,real_inner_self_eq_norm_sq] at he
    apply Cx.ext
    · rw [Cx.fst_zero,← norm_eq_zero]
      nlinarith [sq_nonneg ‖snd x‖]
    · rw [Cx.snd_zero,← norm_eq_zero]
      nlinarith [sq_nonneg ‖fst x‖]

local instance complexHilbertCore : InnerProductSpace.Core ℂ (Cx H) := core
instance complexHilbertNorm : NormedAddCommGroup (Cx H) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := Cx H)
instance complexHilbertInner : InnerProductSpace ℂ (Cx H) := InnerProductSpace.ofCore (𝕜:=ℂ) (F:=Cx H) inferInstance

local instance realHilbertCx : InnerProductSpace ℝ (Cx H) := InnerProductSpace.complexToReal

theorem inner_eq (x y : Cx H) : ⟪x,y⟫_ℂ = cinner x y := rfl

theorem norm_sq (x : Cx H) : ‖x‖ ^ 2 = ‖fst x‖ ^ 2 + ‖snd x‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq]
  change (cinner x x).re = _
  rw [cinner_re,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

theorem norm_fst_le (x : Cx H) : ‖fst x‖ ≤ ‖x‖ := by
  nlinarith [norm_sq x,norm_nonneg x,norm_nonneg (fst x),sq_nonneg ‖snd x‖]

theorem norm_snd_le (x : Cx H) : ‖snd x‖ ≤ ‖x‖ := by
  nlinarith [norm_sq x,norm_nonneg x,norm_nonneg (snd x),sq_nonneg ‖fst x‖]

theorem norm_mk_le (x y : H) : ‖mk x y‖ ≤ ‖x‖+‖y‖ := by
  have h := norm_sq (mk x y)
  rw [fst_mk,snd_mk] at h
  nlinarith [norm_nonneg (mk x y),norm_nonneg x,norm_nonneg y,mul_nonneg (norm_nonneg x) (norm_nonneg y)]

theorem norm_mk_real (x : H) : ‖mk x 0‖ = ‖x‖ := by
  have h := norm_sq (mk x 0)
  simp only [fst_mk,snd_mk,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def coordinatesLinear : Cx H ≃ₗ[ℝ] H × H where
  toFun z := (fst z,snd z)
  invFun z := mk z.1 z.2
  left_inv z := Cx.ext rfl rfl
  right_inv z := Prod.ext rfl rfl
  map_add' _ _ := Prod.ext rfl rfl
  map_smul' r z := by
    change (fst (r • z),snd (r • z)) = (r • fst z,r • snd z)
    change (fst ((r:ℂ) • z),snd ((r:ℂ) • z)) = (r • fst z,r • snd z)
    simp only [Cx.fst_smul,Cx.snd_smul,Complex.ofReal_re,Complex.ofReal_im,zero_smul,sub_zero,zero_add]
def coordinates : Cx H ≃L[ℝ] H × H where
  toLinearEquiv := coordinatesLinear
  continuous_toFun := by
    let T := (coordinatesLinear (H := H)).toLinearMap
    have hT (z : Cx H) : ‖T z‖ ≤ 1*‖z‖ := by
      rw [one_mul]
      change max ‖fst z‖ ‖snd z‖ ≤ ‖z‖
      exact max_le (norm_fst_le z) (norm_snd_le z)
    exact (T.mkContinuous 1 hT).continuous
  continuous_invFun := by
    let T := (coordinatesLinear (H := H)).symm.toLinearMap
    have hT (z : H × H) : ‖T z‖ ≤ 2*‖z‖ := by
      change ‖mk z.1 z.2‖ ≤ 2*‖z‖
      apply (norm_mk_le z.1 z.2).trans
      rw [Prod.norm_def]
      linarith [le_max_left ‖z.1‖ ‖z.2‖,le_max_right ‖z.1‖ ‖z.2‖]
    exact (T.mkContinuous 2 hT).continuous

instance [CompleteSpace H] : CompleteSpace (Cx H) :=
  (completeSpace_congr (e := (coordinates (H := H)).toLinearEquiv.toEquiv)
    (coordinates (H := H)).isUniformEmbedding).mpr inferInstance

def realEmbedding : H →ₗᵢ[ℝ] Cx H where
  toFun x := mk x 0
  map_add' x y := Cx.ext rfl (by simp)
  map_smul' r x := by
    apply Cx.ext
    · change r • x = fst ((r:ℂ) • mk x 0)
      simp only [Cx.fst_smul,Cx.fst_mk,Cx.snd_mk,Complex.ofReal_re,Complex.ofReal_im,zero_smul,sub_zero]
    · change 0 = snd ((r:ℂ) • mk x 0)
      simp only [Cx.snd_smul,Cx.fst_mk,Cx.snd_mk,Complex.ofReal_re,Complex.ofReal_im,zero_smul,smul_zero,zero_add]
  norm_map' := norm_mk_real

def realPartCLM : Cx H →L[ℝ] H :=
  (ContinuousLinearMap.fst ℝ H H).comp (coordinates (H:=H)).toContinuousLinearMap

def imagPartCLM : Cx H →L[ℝ] H :=
  (ContinuousLinearMap.snd ℝ H H).comp (coordinates (H:=H)).toContinuousLinearMap

@[simp] theorem realPartCLM_apply (z : Cx H) : realPartCLM z = fst z := rfl
@[simp] theorem imagPartCLM_apply (z : Cx H) : imagPartCLM z = snd z := rfl

theorem realEmbedding_add_I (x y : H) : realEmbedding x + Complex.I • realEmbedding y = mk x y := by
  apply Cx.ext
  · change fst (mk x 0 + Complex.I • mk y 0) = x
    simp
  · change snd (mk x 0 + Complex.I • mk y 0) = y
    simp

theorem norm_realEmbedding_add_I_left (x y : H) : ‖x‖ ≤ ‖realEmbedding x + Complex.I • realEmbedding y‖ := by
  rw [realEmbedding_add_I]
  exact norm_fst_le (mk x y)

theorem norm_realEmbedding_add_I_right (x y : H) : ‖y‖ ≤ ‖realEmbedding x + Complex.I • realEmbedding y‖ := by
  rw [realEmbedding_add_I]
  exact norm_snd_le (mk x y)

def extendLinear (T : H →L[ℝ] H) : Cx H →ₗ[ℂ] Cx H where
  toFun z := mk (T (fst z)) (T (snd z))
  map_add' x y := Cx.ext (by simp) (by simp)
  map_smul' c z := by
    apply Cx.ext <;> simp only [Cx.fst_smul,Cx.snd_smul,Cx.fst_mk,Cx.snd_mk,map_add,map_sub,map_smul,RingHom.id_apply]

theorem norm_extendLinear_le (T : H →L[ℝ] H) (z : Cx H) :
    ‖extendLinear T z‖ ≤ ‖T‖ * ‖z‖ := by
  have h₁ := T.le_opNorm (fst z)
  have h₂ := T.le_opNorm (snd z)
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq,show fst (extendLinear T z) = T (fst z) from rfl,
    show snd (extendLinear T z) = T (snd z) from rfl,mul_pow,norm_sq,mul_add]
  have h₁' := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  rw [mul_pow] at h₁' h₂'
  exact add_le_add h₁' h₂'

def extendCLM (T : H →L[ℝ] H) : Cx H →L[ℂ] Cx H :=
  (extendLinear T).mkContinuous ‖T‖ (norm_extendLinear_le T)

theorem extendCLM_apply (T : H →L[ℝ] H) (x y : H) :
    extendCLM T (mk x y) = mk (T x) (T y) := rfl

theorem extendCLM_norm (T : H →L[ℝ] H) : ‖extendCLM T‖ = ‖T‖ := by
  apply le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have h := (extendCLM T).le_opNorm (mk x 0)
  rw [extendCLM_apply,map_zero,norm_mk_real,norm_mk_real] at h
  exact h

variable [CompleteSpace H]

theorem extendCLM_star (T : H →L[ℝ] H) : extendCLM (star T) = star (extendCLM T) := by
  change extendCLM T.adjoint = (extendCLM T).adjoint
  rw [eq_adjoint_iff]
  intro x y
  rw [inner_eq,inner_eq]
  apply Complex.ext <;> simp only [cinner_re,cinner_im]
  · change ⟪star T (fst x),fst y⟫_ℝ + ⟪star T (snd x),snd y⟫_ℝ =
      ⟪fst x,T (fst y)⟫_ℝ + ⟪snd x,T (snd y)⟫_ℝ
    simp only [star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  · change ⟪star T (fst x),snd y⟫_ℝ - ⟪star T (snd x),fst y⟫_ℝ =
      ⟪fst x,T (snd y)⟫_ℝ - ⟪snd x,T (fst y)⟫_ℝ
    simp only [star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

def extendHom : (H →L[ℝ] H) →⋆ₐ[ℝ] (Cx H →L[ℂ] Cx H) where
  toFun := extendCLM
  map_zero' := by ext z <;> simp [extendCLM,extendLinear]
  map_add' T S := by ext z <;> simp [extendCLM,extendLinear]
  map_mul' T S := by ext z <;> rfl
  map_one' := by ext z <;> rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    apply ContinuousLinearMap.ext
    intro z
    apply Cx.ext
    · change r • fst z = fst ((r:ℂ) • z)
      simp only [Cx.fst_smul,Complex.ofReal_re,Complex.ofReal_im,zero_smul,sub_zero]
    · change r • snd z = snd ((r:ℂ) • z)
      simp only [Cx.snd_smul,Complex.ofReal_re,Complex.ofReal_im,zero_smul,zero_add]
  map_star' := extendCLM_star

section Restrict

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local instance realHilbertK : InnerProductSpace ℝ K := InnerProductSpace.complexToReal

theorem restrictCLM_star (T : K →L[ℂ] K) :
    (star T).restrictScalars ℝ = star (T.restrictScalars ℝ) := by
  change T.adjoint.restrictScalars ℝ = (T.restrictScalars ℝ).adjoint
  rw [eq_adjoint_iff]
  intro x y
  change (Complex.re ⟪T.adjoint x,y⟫_ℂ) = Complex.re ⟪x,T y⟫_ℂ
  exact congrArg Complex.re (ContinuousLinearMap.adjoint_inner_left T y x)

def restrictHom : (K →L[ℂ] K) →⋆ₐ[ℝ] (K →L[ℝ] K) where
  toFun T := T.restrictScalars ℝ
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  commutes' _ := rfl
  map_star' := restrictCLM_star

theorem restrictHom_norm (T : K →L[ℂ] K) : ‖restrictHom T‖ = ‖T‖ := rfl

end Restrict

end Bost.Criterion.Haar.RealHilbertComplexification
