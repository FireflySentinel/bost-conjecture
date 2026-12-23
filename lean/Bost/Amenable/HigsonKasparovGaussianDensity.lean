module

public import Bost.Amenable.HigsonKasparovGaussianEmbedding
public import Bost.Amenable.HigsonKasparovGaussianFourier

@[expose] public noncomputable section

open MeasureTheory Filter Set FourierTransform
open scoped InnerProductSpace FourierTransform SchwartzMap ContDiff

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem eq_zero_of_inner_translatedGaussian (c : ℝ) (hc : 0<c) (u : L2 E)
    (hu : ∀ x, ⟪translatedGaussian c hc x,u⟫_ℂ=0) : u=0 := by
  let q := Deformation.fourierEquiv u
  have hlocal : LocallyIntegrable (fun z : E => star (q z)*gaussianSpectrumValue c z) := by
    exact ((Lp.memLp q).star.integrable_mul (gaussianSpectrumValue_memLp c hc)).locallyIntegrable
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal (fun ψ hψ hψsupport => by
    let φ : 𝓢(E,ℂ) := (show HasCompactSupport (Complex.ofRealCLM ∘ ψ) from
      hψsupport.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψ)
    let k := (𝓕⁻ φ : 𝓢(E,ℂ))
    let T := convolutionOp (k : E → ℂ) k.continuous k.integrable 1
    let S := convolutionSymbol (k : E → ℂ) k.continuous k.integrable 1
    have hS (z : E) : S z=(ψ z : ℂ) := by
      rw [show S z=convolutionSymbol (k : E → ℂ) k.continuous k.integrable 1 z from rfl,convolutionSymbol_apply,convolutionSymbol_fourier,one_smul]
      have he := congrFun (SchwartzMap.fourier_coe k) z
      change (𝓕 k : 𝓢(E,ℂ)) z=𝓕 (k : E → ℂ) z at he
      rw [← he]
      change (𝓕 (𝓕⁻ φ : 𝓢(E,ℂ)) : 𝓢(E,ℂ)) z=_
      rw [fourier_fourierInv_eq]
      rfl
    have hT : ⟪u,T (gaussianLp c hc)⟫_ℂ=0 := by
      let l := innerSL ℂ u
      change l (T (gaussianLp c hc))=0
      rw [show T (gaussianLp c hc)=convolutionOp (k : E → ℂ) k.continuous k.integrable 1 (gaussianLp c hc) from rfl,
        convolutionOp_apply,← l.integral_comp_comm
        (integrable_convolutionIntegrand (k : E → ℂ) k.continuous k.integrable 1 (gaussianLp c hc))]
      apply integral_eq_zero_of_ae
      exact ae_of_all _ fun x => by
        change l (k x • shiftOp (-(1:ℝ) • x) (gaussianLp c hc))=0
        rw [neg_one_smul,map_smul]
        change k x • ⟪u,translatedGaussian c hc x⟫_ℂ=0
        rw [inner_eq_zero_symm.mp (hu x),smul_zero]
    have he : Deformation.fourierEquiv (T (gaussianLp c hc))=mulOp S (gaussianSpectrumLp c hc) := by
      rw [show T (gaussianLp c hc)=convolutionOp (k : E → ℂ) k.continuous k.integrable 1 (gaussianLp c hc) from rfl,
        convolutionOp_eq_multiplier,multiplier,transfer_repr,gaussianLp_fourier]
    have hp : ⟪q,mulOp S (gaussianSpectrumLp c hc)⟫_ℂ=0 := by
      rw [← he]
      exact (Deformation.fourierEquiv.inner_map_map _ _).trans hT
    rw [L2.inner_def] at hp
    calc
      _ = ∫ z, ⟪q z,(mulOp S (gaussianSpectrumLp c hc)) z⟫_ℂ := by
        apply integral_congr_ae
        filter_upwards [mulOp_ae S (gaussianSpectrumLp c hc),
          gaussianSpectrumLp_ae (E:=E) c hc] with z h₁ h₂
        rw [RCLike.inner_apply,h₁,hS,h₂,Complex.real_smul,starRingEnd_apply]
        ring
      _ = 0 := hp)
  have hq : q=0 := Lp.eq_zero_iff_ae_eq_zero.mpr (hz.mono fun z h =>
    star_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (gaussianSpectrumValue_ne_zero c hc z)))
  apply Deformation.fourierEquiv.injective
  exact hq.trans (map_zero Deformation.fourierEquiv).symm

theorem eq_zero_of_inner_coherentGaussian (c : ℝ) (hc : 0<c) (u : L2 E)
    (hu : ∀ x, ⟪coherentGaussian c hc x,u⟫_ℂ=0) : u=0 := by
  apply eq_zero_of_inner_translatedGaussian c hc u
  intro x
  have hn : (‖gaussianLp (E:=E) c hc‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gaussianLp_ne_zero c hc))
  have h := hu x
  rw [coherentGaussian,inner_smul_left] at h
  exact (mul_eq_zero.mp h).resolve_left (star_ne_zero.mpr (inv_ne_zero hn))

theorem finiteGaussianEmbedding_surjective (c : ℝ) (hc : 0<c) :
    Function.Surjective (finiteGaussianEmbedding (E:=E) c hc) := by
  let L := finiteGaussianEmbedding (E:=E) c hc
  let R := L.toLinearMap.range
  have hR : IsClosed (R : Set (L2 E)) := L.isometry.isUniformInducing.isComplete_range.isClosed
  let : CompleteSpace R := hR.completeSpace_coe
  have htop : R=⊤ := Submodule.orthogonal_eq_bot_iff.mp (by
    rw [Submodule.eq_bot_iff]
    intro u hu
    apply eq_zero_of_inner_coherentGaussian c hc
    intro x
    have hx : coherentGaussian c hc x ∈ R :=
      ⟨gaussianKernelVector c hc x,finiteGaussianEmbedding_vector c hc x⟩
    exact (Submodule.mem_orthogonal _ _).mp hu _ hx)
  exact LinearMap.range_eq_top.mp htop

def finiteGaussianUnitary (c : ℝ) (hc : 0<c) :
    GaussianHilbert (H:=E) c hc ≃ₗᵢ[ℂ] L2 E :=
  LinearIsometryEquiv.ofSurjective (finiteGaussianEmbedding c hc) (finiteGaussianEmbedding_surjective c hc)

theorem finiteGaussianUnitary_vector (c : ℝ) (hc : 0<c) (x : E) :
    finiteGaussianUnitary c hc (gaussianKernelVector c hc x)=coherentGaussian c hc x :=
  finiteGaussianEmbedding_vector c hc x

end Bost.Amenable.HigsonKasparov
