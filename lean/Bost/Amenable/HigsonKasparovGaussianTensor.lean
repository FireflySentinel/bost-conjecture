module

public import Bost.Amenable.HigsonKasparovGaussianEmbedding
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

@[expose] public noncomputable section

open Set Topology Filter UniformSpace ContinuousLinearMap
open scoped InnerProductSpace TensorProduct

namespace Bost.Amenable.HigsonKasparov

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : ℝ) (hc : 0<c)

abbrev GaussianTensor (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : ℝ) (hc : 0<c) :=
  Completion (GaussianHilbert (H:=E) c hc ⊗[ℂ] GaussianHilbert (H:=V) c hc)

def gaussianTensorVector (x : WithLp 2 (E × V)) : GaussianTensor E V c hc :=
  (gaussianKernelVector c hc x.fst ⊗ₜ[ℂ] gaussianKernelVector c hc x.snd :
    GaussianHilbert (H:=E) c hc ⊗[ℂ] GaussianHilbert (H:=V) c hc)

theorem gaussianTensorVector_gram (x y : WithLp 2 (E × V)) :
    ⟪gaussianTensorVector c hc x,gaussianTensorVector c hc y⟫_ℂ =
      ⟪gaussianKernelVector c hc x,gaussianKernelVector c hc y⟫_ℂ := by
  rw [gaussianTensorVector,gaussianTensorVector,Completion.inner_coe,TensorProduct.inner_tmul,
    gaussianKernelVector_inner,gaussianKernelVector_inner,gaussianKernelVector_inner,
    WithLp.prod_norm_sq_eq_of_L2,← Complex.ofReal_mul,← Real.exp_add]
  apply congrArg (fun r : ℝ => (Real.exp r : ℂ))
  change -(c*‖x.fst-y.fst‖^2/2)+ -(c*‖x.snd-y.snd‖^2/2)=
    -(c*(‖x.fst-y.fst‖^2+‖x.snd-y.snd‖^2)/2)
  ring

def gaussianTensorEmbedding :
    GaussianHilbert (H:=WithLp 2 (E × V)) c hc →ₗᵢ[ℂ] GaussianTensor E V c hc :=
  gramIsometry (gaussianKernelVector_span_dense c hc) (gaussianTensorVector_gram c hc)

theorem gaussianTensorEmbedding_vector (x : WithLp 2 (E × V)) :
    gaussianTensorEmbedding c hc (gaussianKernelVector c hc x)=gaussianTensorVector c hc x :=
  gramIsometry_apply _ _ x

private theorem mem_closedSubmodule_of_dense_span {I W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {f : I → W} (hf : Dense (Submodule.span ℂ (range f) : Set W))
    (F : W →ₗ[ℂ] Z) (hF : Continuous F) (S : Submodule ℂ Z) (hS : IsClosed (S : Set Z))
    (h : ∀ i, F (f i) ∈ S) (w : W) : F w ∈ S := by
  apply (hS.preimage hF).closure_subset (closure_mono ?_ (hf w))
  change (Submodule.span ℂ (range f)) ≤ S.comap F
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)

theorem gaussianTensorEmbedding_surjective :
    Function.Surjective (gaussianTensorEmbedding (E:=E) (V:=V) c hc) := by
  let W := GaussianHilbert (H:=E) c hc
  let Z := GaussianHilbert (H:=V) c hc
  let L := gaussianTensorEmbedding (E:=E) (V:=V) c hc
  let S := L.toLinearMap.range
  let j : W ⊗[ℂ] Z →L[ℂ] GaussianTensor E V c hc := Completion.toComplL
  have hS : IsClosed (S : Set (GaussianTensor E V c hc)) :=
    L.isometry.isUniformInducing.isComplete_range.isClosed
  have h₀ (x : E) (y : V) : j (gaussianKernelVector c hc x ⊗ₜ[ℂ] gaussianKernelVector c hc y) ∈ S := by
    let p : WithLp 2 (E × V) := WithLp.toLp 2 (x,y)
    exact ⟨gaussianKernelVector c hc p,gaussianTensorEmbedding_vector c hc p⟩
  have h₁ (x : E) (v : Z) : j (gaussianKernelVector c hc x ⊗ₜ[ℂ] v) ∈ S := by
    let F := j.toLinearMap.comp ((TensorProduct.mk ℂ W Z) (gaussianKernelVector c hc x))
    have hF : Continuous F := j.continuous.comp ((TensorProduct.continuous_tmul (𝕜:=ℂ)).comp
      ((continuous_const : Continuous fun _ : Z => gaussianKernelVector c hc x).prodMk continuous_id))
    exact mem_closedSubmodule_of_dense_span (gaussianKernelVector_span_dense c hc) F hF S hS
      (h₀ x) v
  have h₂ (u : W) (v : Z) : j (u ⊗ₜ[ℂ] v) ∈ S := by
    let F := j.toLinearMap.comp ((TensorProduct.mk ℂ W Z).flip v)
    have hF : Continuous F := j.continuous.comp ((TensorProduct.continuous_tmul (𝕜:=ℂ)).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : W => v)))
    exact mem_closedSubmodule_of_dense_span (gaussianKernelVector_span_dense c hc) F hF S hS
      (fun x => h₁ x v) u
  have h₃ (u : W ⊗[ℂ] Z) : j u ∈ S := by
    induction u using TensorProduct.inductionOn with
    | tmul u v => exact h₂ u v
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  intro z
  exact closure_minimal (by rintro _ ⟨u,rfl⟩; exact h₃ u) hS (Completion.denseRange_coe z)

def gaussianTensorUnitary :
    GaussianHilbert (H:=WithLp 2 (E × V)) c hc ≃ₗᵢ[ℂ] GaussianTensor E V c hc :=
  LinearIsometryEquiv.ofSurjective (gaussianTensorEmbedding c hc) (gaussianTensorEmbedding_surjective c hc)

theorem gaussianTensorUnitary_vector (x : WithLp 2 (E × V)) :
    gaussianTensorUnitary c hc (gaussianKernelVector c hc x)=gaussianTensorVector c hc x :=
  gaussianTensorEmbedding_vector c hc x

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ V] in
theorem leftOrthogonalInclusion_isometry :
    Isometry (fun x : E => WithLp.toLp 2 (x,(0:V))) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x-y‖^2+‖(0:V)-0‖^2=‖x-y‖^2
  simp

def gaussianTensorVacuum : GaussianHilbert (H:=E) c hc →ₗᵢ[ℂ] GaussianTensor E V c hc where
  toLinearMap := (Completion.toComplL : (GaussianHilbert (H:=E) c hc ⊗[ℂ]
    GaussianHilbert (H:=V) c hc) →L[ℂ] GaussianTensor E V c hc).toLinearMap.comp
      ((TensorProduct.mk ℂ _ _).flip (gaussianKernelVector c hc (0:V)))
  norm_map' u := by
    change ‖((u ⊗ₜ[ℂ] gaussianKernelVector c hc (0:V) :
      GaussianHilbert (H:=E) c hc ⊗[ℂ] GaussianHilbert (H:=V) c hc) : GaussianTensor E V c hc)‖=‖u‖
    rw [Completion.norm_coe,TensorProduct.norm_tmul,gaussianKernelVector_norm,mul_one]

theorem gaussianTensorUnitary_inclusion :
    (gaussianTensorUnitary (E:=E) (V:=V) c hc).toLinearIsometry.comp
      (gaussianIsometry c hc (fun x : E => WithLp.toLp 2 (x,(0:V)))
        leftOrthogonalInclusion_isometry)=gaussianTensorVacuum c hc := by
  apply gaussianLinearIsometry_ext c hc
  intro x
  change gaussianTensorUnitary c hc
      (gaussianIsometry c hc (fun x : E => WithLp.toLp 2 (x,(0:V)))
        leftOrthogonalInclusion_isometry (gaussianKernelVector c hc x))=_
  rw [gaussianIsometry_vector,gaussianTensorUnitary_vector]
  rfl

end Bost.Amenable.HigsonKasparov
