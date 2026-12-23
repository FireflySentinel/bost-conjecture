module

public import Bost.Amenable.HigsonKasparovTwoPoint

@[expose] public noncomputable section

namespace Bost.Amenable.HigsonKasparov

variable {B : Type*} [CStarAlgebra B]

theorem positiveSpectralPart_add (r : ℝ) (S T : B) :
    positiveSpectralPart r (S+T) = positiveSpectralPart r S + ((1/2 : ℝ)*r⁻¹) • T := by
  simp only [positiveSpectralPart,smul_add,smul_smul]
  abel

theorem positiveSpectralPart_sub (r : ℝ) (S T : B) :
    positiveSpectralPart r (S-T) = positiveSpectralPart r S - ((1/2 : ℝ)*r⁻¹) • T := by
  rw [positiveSpectralPart,positiveSpectralPart,smul_sub,← add_sub_assoc,smul_sub,smul_smul]

theorem positiveSpectralPart_scaled (s : ℝ) (hs : s ≠ 0) (T : B) :
    s • (positiveSpectralPart s T + positiveSpectralPart s T - 1) = T := by
  rw [positiveSpectralPart,← add_smul]
  have h : (1/2:ℝ)+(1/2:ℝ) = 1 := by norm_num
  rw [h,one_smul,add_sub_cancel_left,smul_smul,mul_inv_cancel₀ hs,one_smul]

theorem spectral_interpolation (r s : ℝ) (hs : s ≠ 0) (S L T : B) :
    positiveSpectralPart s T * positiveSpectralPart r (S+s • L) +
      (1-positiveSpectralPart s T) * positiveSpectralPart r (S-s • L) =
        positiveSpectralPart r (S+T*L) := by
  let q := positiveSpectralPart s T
  let a := positiveSpectralPart r S
  let b := ((1/2 : ℝ)*r⁻¹) • (s • L)
  rw [positiveSpectralPart_add r S (s • L),positiveSpectralPart_sub r S (s • L),
    positiveSpectralPart_add r S (T*L)]
  change q*(a+b) + (1-q)*(a-b) = a + ((1/2 : ℝ)*r⁻¹) • (T*L)
  have he : (q+q-1)*b = ((1/2 : ℝ)*r⁻¹) • (T*L) := by
    change (q+q-1) * (((1/2 : ℝ)*r⁻¹) • (s • L)) = _
    rw [mul_smul_comm, mul_smul_comm, ← smul_mul_assoc, positiveSpectralPart_scaled s hs T]
  rw [← he]
  noncomm_ring

def spectralBlend (r : ℝ) (T X Y : B) : B :=
  positiveSpectralPart r T * X + (1-positiveSpectralPart r T) * Y

theorem spectralBlend_eq (r : ℝ) (T X : B) : spectralBlend r T X X = X := by
  rw [spectralBlend]
  noncomm_ring

theorem spectralBlend_nested (r s : ℝ) (S L T X Y : B) (hzero : s = 0 → T = 0) :
    spectralBlend s T (spectralBlend r (S+s • L) X Y) (spectralBlend r (S-s • L) X Y) =
      spectralBlend r (S+T*L) X Y := by
  by_cases hs : s = 0
  · rw [hs,hzero hs,zero_smul,add_zero,sub_zero,zero_mul,add_zero,spectralBlend_eq]
  · let Q := positiveSpectralPart s T
    let U := positiveSpectralPart r (S+s • L)
    let V := positiveSpectralPart r (S-s • L)
    have h : Q*U+(1-Q)*V = positiveSpectralPart r (S+T*L) := spectral_interpolation r s hs S L T
    simp only [spectralBlend]
    change Q*(U*X+(1-U)*Y) + (1-Q)*(V*X+(1-V)*Y) =
      positiveSpectralPart r (S+T*L)*X+(1-positiveSpectralPart r (S+T*L))*Y
    rw [← h]
    noncomm_ring

variable {A : Type*} [CStarAlgebra A]

theorem spectralPair_eq_blend (ι : A →⋆ₐ[ℂ] B) (r : ℝ) (T : B) (hstar : IsSelfAdjoint T)
    (hsq : T*T = r^2 • (1 : B)) (hcomm : ∀ a, Commute T (ι a)) (x y : A)
    (hxy : r = 0 → x = y) :
    spectralPair ι r T hstar hsq hcomm (x,y) = spectralBlend r T (ι x) (ι y) := by
  rw [spectralPair_apply]
  by_cases hz : r = 0
  · rw [ite_eq_left hz,hxy hz,spectralBlend_eq]
  · rw [ite_eq_right hz]
    rfl

end Bost.Amenable.HigsonKasparov
