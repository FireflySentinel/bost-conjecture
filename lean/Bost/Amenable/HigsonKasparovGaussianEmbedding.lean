module

public import Bost.Amenable.HigsonKasparovGaussianKernel
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

section Gram

variable {I W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  {u : I → W} {v : I → Z}

omit [CompleteSpace Z] in
private theorem linearCombination_inner_gram (h : ∀ i j, ⟪v i,v j⟫_ℂ=⟪u i,u j⟫_ℂ)
    (a b : I →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ v a,Finsupp.linearCombination ℂ v b⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ u a,Finsupp.linearCombination ℂ u b⟫_ℂ := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum_inner,Finsupp.inner_sum,
    inner_smul_left,inner_smul_right,h]

omit [CompleteSpace Z] in
theorem linearCombination_norm_gram (h : ∀ i j, ⟪v i,v j⟫_ℂ=⟪u i,u j⟫_ℂ)
    (a : I →₀ ℂ) : ‖Finsupp.linearCombination ℂ v a‖=‖Finsupp.linearCombination ℂ u a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),← inner_self_eq_norm_sq (𝕜:=ℂ),
    linearCombination_inner_gram h]

theorem denseRange_linearCombination (hu : Dense (Submodule.span ℂ (range u) : Set W)) :
    DenseRange (Finsupp.linearCombination ℂ u) := by
  change Dense (LinearMap.range (Finsupp.linearCombination ℂ u) : Set W)
  rwa [Finsupp.range_linearCombination]

def gramIsometry (hu : Dense (Submodule.span ℂ (range u) : Set W))
    (h : ∀ i j, ⟪v i,v j⟫_ℂ=⟪u i,u j⟫_ℂ) : W →ₗᵢ[ℂ] Z :=
  (Finsupp.linearCombination ℂ v).extendOfIsometry (denseRange_linearCombination hu)
    (linearCombination_norm_gram h)

theorem gramIsometry_apply (hu : Dense (Submodule.span ℂ (range u) : Set W))
    (h : ∀ i j, ⟪v i,v j⟫_ℂ=⟪u i,u j⟫_ℂ) (i : I) :
    gramIsometry hu h (u i)=v i := by
  simpa only [Finsupp.linearCombination_single,one_smul,gramIsometry] using
    (Finsupp.linearCombination ℂ v).extendOfIsometry_eq (denseRange_linearCombination hu)
      (linearCombination_norm_gram h) (Finsupp.single i 1)

end Gram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (c : ℝ) (hc : 0<c)

theorem gaussianKernelSpan_dense :
    Dense ((Submodule.span ℂ {RKHS.kerFun (GaussianHilbert (H:=H) c hc) x v | (x) (v)}) :
      Set (GaussianHilbert (H:=H) c hc)) := by
  rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,RKHS.kerFun_dense,Submodule.top_coe]

theorem gaussianKernelVector_smul (x : H) (v : ℂ) :
    v • gaussianKernelVector c hc x=RKHS.kerFun (GaussianHilbert (H:=H) c hc) x v := by
  change v • RKHS.kerFun (GaussianHilbert (H:=H) c hc) x 1=_
  rw [← map_smul,smul_eq_mul,mul_one]

theorem gaussianKernelVector_span_dense :
    Dense (Submodule.span ℂ (range (gaussianKernelVector (H:=H) c hc)) :
      Set (GaussianHilbert (H:=H) c hc)) := by
  apply (gaussianKernelSpan_dense c hc).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x,v,rfl⟩
  rw [← gaussianKernelVector_smul]
  exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x,rfl⟩)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gaussianIsometry (i : E → H) (hi : Isometry i) :
    GaussianHilbert (H:=E) c hc →ₗᵢ[ℂ] GaussianHilbert (H:=H) c hc :=
  gramIsometry (gaussianKernelVector_span_dense c hc) (v:=fun x => gaussianKernelVector c hc (i x))
    fun x y => by
      rw [gaussianKernelVector_inner,gaussianKernelVector_inner,← dist_eq_norm,← dist_eq_norm,hi.dist_eq]

theorem gaussianIsometry_vector (i : E → H) (hi : Isometry i) (x : E) :
    gaussianIsometry c hc i hi (gaussianKernelVector c hc x)=gaussianKernelVector c hc (i x) :=
  gramIsometry_apply _ _ x

theorem gaussianLinearIsometry_ext {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f g : GaussianHilbert (H:=E) c hc →ₗᵢ[ℂ] W}
    (h : ∀ x, f (gaussianKernelVector c hc x)=g (gaussianKernelVector c hc x)) : f=g := by
  apply LinearIsometry.ext
  exact congrFun (Continuous.ext_on (gaussianKernelVector_span_dense c hc) f.continuous g.continuous
    (fun z hz => by
      induction hz using Submodule.span_induction with
      | mem y hy => obtain ⟨x,rfl⟩ := hy; exact h x
      | zero => rw [map_zero,map_zero]
      | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
      | smul r x _ hx => rw [map_smul,map_smul,hx]))

theorem gaussianIsometry_comp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (i : E → H) (hi : Isometry i) (j : H → V) (hj : Isometry j) :
    gaussianIsometry c hc (j ∘ i) (hj.comp hi)=
      (gaussianIsometry c hc j hj).comp (gaussianIsometry c hc i hi) := by
  apply gaussianLinearIsometry_ext c hc
  intro x
  change gaussianIsometry c hc (j ∘ i) (hj.comp hi) (gaussianKernelVector c hc x)=
    gaussianIsometry c hc j hj (gaussianIsometry c hc i hi (gaussianKernelVector c hc x))
  rw [gaussianIsometry_vector,gaussianIsometry_vector,gaussianIsometry_vector]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def finiteGaussianEmbedding : GaussianHilbert (H:=E) c hc →ₗᵢ[ℂ] Deformation.L2 E :=
  gramIsometry (gaussianKernelVector_span_dense c hc) (v:=coherentGaussian c hc) (by
    intro x y
    rw [coherentGaussian_inner,gaussianKernelVector_inner])

theorem finiteGaussianEmbedding_vector (x : E) :
    finiteGaussianEmbedding c hc (gaussianKernelVector c hc x)=coherentGaussian c hc x :=
  gramIsometry_apply _ _ x

end Bost.Amenable.HigsonKasparov
