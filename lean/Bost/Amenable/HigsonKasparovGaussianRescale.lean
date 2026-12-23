module

public import Bost.Amenable.HigsonKasparovGaussianAction
public import Bost.Amenable.HigsonKasparovAffineHomotopy
public import Bost.Amenable.HigsonKasparovGaussianHeat

@[expose] public noncomputable section

open Set Topology Filter ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem gaussianRescale_gram (c d : ℝ) (hc : 0<c) (hd : 0<d) (x y : H) :
    ⟪gaussianKernelVector d hd (Real.sqrt (c/d) • x),gaussianKernelVector d hd (Real.sqrt (c/d) • y)⟫_ℂ =
      ⟪gaussianKernelVector c hc x,gaussianKernelVector c hc y⟫_ℂ := by
  rw [gaussianKernelVector_inner,gaussianKernelVector_inner,← smul_sub,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (div_nonneg hc.le hd.le)]
  apply congrArg (fun t : ℝ => (Real.exp t : ℂ))
  field_simp [hd.ne']

def gaussianRescaleEmbedding (c d : ℝ) (hc : 0<c) (hd : 0<d) :
    GaussianHilbert (H:=H) c hc →ₗᵢ[ℂ] GaussianHilbert (H:=H) d hd :=
  gramIsometry (gaussianKernelVector_span_dense c hc) (gaussianRescale_gram c d hc hd)

theorem gaussianRescaleEmbedding_vector (c d : ℝ) (hc : 0<c) (hd : 0<d) (x : H) :
    gaussianRescaleEmbedding c d hc hd (gaussianKernelVector c hc x)=
      gaussianKernelVector d hd (Real.sqrt (c/d) • x) := gramIsometry_apply _ _ x

theorem gaussianRescaleEmbedding_surjective (c d : ℝ) (hc : 0<c) (hd : 0<d) :
    Function.Surjective (gaussianRescaleEmbedding (H:=H) c d hc hd) := by
  let L := gaussianRescaleEmbedding (H:=H) c d hc hd
  have hs : DenseRange L := by
    apply (gaussianKernelVector_span_dense d hd).mono
    change (Submodule.span ℂ (range fun x : H => gaussianKernelVector d hd x)) ≤ L.toLinearMap.range
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have h : Real.sqrt (c/d) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hc hd)).ne'
    refine ⟨gaussianKernelVector c hc ((Real.sqrt (c/d))⁻¹ • x),?_⟩
    change gaussianRescaleEmbedding c d hc hd (gaussianKernelVector c hc ((Real.sqrt (c/d))⁻¹ • x))=_
    rw [gaussianRescaleEmbedding_vector,smul_smul,mul_inv_cancel₀ h,one_smul]
  intro x
  exact L.isometry.isUniformInducing.isComplete_range.isClosed.closure_subset (hs x)

def gaussianRescale (c d : ℝ) (hc : 0<c) (hd : 0<d) :
    GaussianHilbert (H:=H) c hc ≃ₗᵢ[ℂ] GaussianHilbert (H:=H) d hd :=
  LinearIsometryEquiv.ofSurjective (gaussianRescaleEmbedding c d hc hd)
    (gaussianRescaleEmbedding_surjective c d hc hd)

theorem gaussianRescale_vector (c d : ℝ) (hc : 0<c) (hd : 0<d) (x : H) :
    gaussianRescale c d hc hd (gaussianKernelVector c hc x)=
      gaussianKernelVector d hd (Real.sqrt (c/d) • x) :=
  gaussianRescaleEmbedding_vector c d hc hd x

theorem gaussianRescale_intertwines_heat (c d : ℝ) (hc : 0<c) (hd : 0<d) (r : ℝ)
    (hr : r ∈ Icc (0:ℝ) 1) (x : GaussianHilbert (H:=H) c hc) :
    gaussianRescale c d hc hd (gaussianHeat c hc r hr x) =
      gaussianHeat d hd r hr (gaussianRescale c d hc hd x) := by
  let U := (gaussianRescale (H:=H) c d hc hd).toContinuousLinearEquiv.toContinuousLinearMap
  have h : U.comp (gaussianHeat c hc r hr) = (gaussianHeat d hd r hr).comp U := by
    apply gaussianCLM_ext c hc
    intro x
    change gaussianRescale c d hc hd (gaussianHeat c hc r hr (gaussianKernelVector c hc x)) =
      gaussianHeat d hd r hr (gaussianRescale c d hc hd (gaussianKernelVector c hc x))
    rw [gaussianHeat_vector,map_smul,gaussianRescale_vector,gaussianRescale_vector,gaussianHeat_vector]
    have hs : Real.sqrt (c/d) • (r • x)=r • (Real.sqrt (c/d) • x) := smul_comm _ _ _
    rw [hs,gaussianHeatCoefficient,gaussianHeatCoefficient,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,Real.sq_sqrt (div_nonneg hc.le hd.le)]
    congr 1
    apply congrArg (fun t : ℝ => (Real.exp t : ℂ))
    field_simp [hd.ne']
  exact DFunLike.congr_fun h x

theorem gaussianRescale_intertwines {G : Type*} [Group G] (A : AffineData H G)
    (c d : ℝ) (hc : 0<c) (hd : 0<d) (g : G) :
    (gaussianRescale c d hc hd).toLinearIsometry.comp
      (gaussianAffineRepresentation c hc A g).toLinearIsometry =
    (gaussianAffineRepresentation d hd (scaleCocycle A (Real.sqrt (c/d))) g).toLinearIsometry.comp
      (gaussianRescale c d hc hd).toLinearIsometry := by
  apply gaussianLinearIsometry_ext c hc
  intro x
  change gaussianRescale c d hc hd (gaussianAffineOperator c hc (affineIsometry A g)
    (gaussianKernelVector c hc x)) = gaussianAffineOperator d hd
      (affineIsometry (scaleCocycle A (Real.sqrt (c/d))) g)
      (gaussianRescale c d hc hd (gaussianKernelVector c hc x))
  rw [gaussianAffineOperator_vector,gaussianRescale_vector,gaussianRescale_vector,gaussianAffineOperator_vector]
  congr 1
  simp only [affineIsometry_apply,scaleCocycle,smul_add,map_smul]

theorem gaussianScaledRepresentation_continuous {G : Type*} [Group G] [TopologicalSpace G]
    (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (c : ℝ) (hc : 0<c) (u : GaussianHilbert (H:=H) c hc) :
    Continuous (fun p : ℝ × G => gaussianAffineRepresentation c hc (scaleCocycle A p.1) p.2 u) := by
  let W := GaussianHilbert (H:=H) c hc
  let U (p : ℝ × G) (x : W) := gaussianAffineRepresentation c hc (scaleCocycle A p.1) p.2 x
  change Continuous (fun p : ℝ × G => U p u)
  apply Bost.KK.External.continuous_of_dense_isometric U
    (fun p => (gaussianAffineRepresentation c hc (scaleCocycle A p.1) p.2).isometry)
    (gaussianKernelSpan_dense c hc) _ u
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨y,v,rfl⟩ := hx
      have he : Continuous fun p : ℝ × G => affineIsometry (scaleCocycle A p.1) p.2 y := by
        simp only [affineIsometry_apply,scaleCocycle]
        exact ((hlinear y).comp continuous_snd).add (continuous_fst.smul (hcocycle.comp continuous_snd))
      have h (p : ℝ × G) : U p (RKHS.kerFun (GaussianHilbert (H:=H) c hc) y v) =
          RKHS.kerFun (GaussianHilbert (H:=H) c hc) (affineIsometry (scaleCocycle A p.1) p.2 y) v :=
        gaussianAffineOperator_kerFun c hc (affineIsometry (scaleCocycle A p.1) p.2) y v
      rw [funext h]
      exact (continuous_gaussianKerFun c hc v).comp he
  | zero =>
      have h (p : ℝ × G) : U p 0=0 := map_zero (gaussianAffineRepresentation c hc (scaleCocycle A p.1) p.2)
      rw [funext h]
      exact continuous_const
  | add x y _ _ hx hy =>
      have h (p : ℝ × G) : U p (x+y)=U p x+U p y := map_add _ _ _
      rw [funext h]
      exact hx.add hy
  | smul r x _ hx =>
      have h (p : ℝ × G) : U p (r • x)=r • U p x := map_smul _ _ _
      rw [funext h]
      exact (continuous_const : Continuous fun _ : ℝ × G => r).smul hx

end Bost.Amenable.HigsonKasparov
