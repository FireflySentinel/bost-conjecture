module

public import Bost.Amenable.HigsonKasparovGaussianEmbedding
public import Bost.Amenable.HigsonKasparovAffineStage
public import Bost.KK.External.PreHilbert

@[expose] public noncomputable section

open Filter Set Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (c : ℝ) (hc : 0<c)

def gaussianAffineOperator (e : H ≃ᵃⁱ[ℝ] H) :
    GaussianHilbert (H:=H) c hc ≃ₗᵢ[ℂ] GaussianHilbert (H:=H) c hc := by
  let L := gaussianIsometry c hc e e.isometry
  have hd : DenseRange L := by
    apply (gaussianKernelVector_span_dense c hc).mono
    have hle : Submodule.span ℂ (range (gaussianKernelVector (H:=H) c hc)) ≤
        LinearMap.range L.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      refine ⟨gaussianKernelVector c hc (e.symm x),?_⟩
      change gaussianIsometry c hc e e.isometry (gaussianKernelVector c hc (e.symm x))=_
      rw [gaussianIsometry_vector,e.apply_symm_apply]
    exact hle
  exact LinearIsometryEquiv.ofSurjective L fun x =>
    L.isometry.isUniformInducing.isComplete_range.isClosed.closure_subset (hd x)

theorem gaussianAffineOperator_vector (e : H ≃ᵃⁱ[ℝ] H) (x : H) :
    gaussianAffineOperator c hc e (gaussianKernelVector c hc x)=
      gaussianKernelVector c hc (e x) := by
  change gaussianIsometry c hc e e.isometry (gaussianKernelVector c hc x)=_
  exact gaussianIsometry_vector c hc e e.isometry x

theorem gaussianAffineOperator_kerFun (e : H ≃ᵃⁱ[ℝ] H) (x : H) (v : ℂ) :
    gaussianAffineOperator c hc e (RKHS.kerFun (GaussianHilbert (H:=H) c hc) x v) =
      RKHS.kerFun (GaussianHilbert (H:=H) c hc) (e x) v := by
  rw [← gaussianKernelVector_smul,← gaussianKernelVector_smul,map_smul,gaussianAffineOperator_vector]

theorem gaussianAffineOperator_one :
    gaussianAffineOperator c hc (AffineIsometryEquiv.refl ℝ H)=1 := by
  apply LinearIsometryEquiv.ext
  exact congrFun (Continuous.ext_on (gaussianKernelSpan_dense c hc)
    (gaussianAffineOperator c hc _).continuous continuous_id
    (fun z hz => by
      induction hz using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨x,v,rfl⟩ := hy
          exact gaussianAffineOperator_kerFun c hc _ x v
      | zero => exact map_zero _
      | add y z _ _ hy hz => rw [map_add,hy,hz]; rfl
      | smul q y _ hy => rw [map_smul,hy]; rfl))

theorem gaussianAffineOperator_comp (e f : H ≃ᵃⁱ[ℝ] H) :
    gaussianAffineOperator c hc (e.trans f)=gaussianAffineOperator c hc f*gaussianAffineOperator c hc e := by
  apply LinearIsometryEquiv.ext
  exact congrFun (Continuous.ext_on (gaussianKernelSpan_dense c hc) (gaussianAffineOperator c hc _).continuous
    (gaussianAffineOperator c hc f*gaussianAffineOperator c hc e).continuous
    (fun z hz => by
      induction hz using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨x,v,rfl⟩ := hy
          change gaussianAffineOperator c hc (e.trans f) (RKHS.kerFun _ x v)=
            gaussianAffineOperator c hc f (gaussianAffineOperator c hc e (RKHS.kerFun _ x v))
          simp only [gaussianAffineOperator_kerFun,AffineIsometryEquiv.coe_trans,Function.comp_apply]
      | zero => rw [map_zero,map_zero]
      | add y z _ _ hy hz => rw [map_add,map_add,hy,hz]
      | smul q y _ hy => rw [map_smul,map_smul,hy]))

theorem continuous_gaussianKerFun (v : ℂ) :
    Continuous fun x : H => RKHS.kerFun (GaussianHilbert (H:=H) c hc) x v := by
  let : Fact ((gaussianKernel (H:=H) c).PosSemidef) := ⟨gaussianKernel_posSemidef c hc⟩
  let W := GaussianHilbert (H:=H) c hc
  have h : Continuous (fun p : H × H => RKHS.kernel W p.1 p.2) := by
    change Continuous (fun p : H × H =>
      RKHS.kernel (RKHS.OfKernel (gaussianKernel c)) p.1 p.2)
    simp only [RKHS.OfKernel.kernel_ofKernel]
    change Continuous (fun p : H × H =>
      (Real.exp (-(c*‖p.1-p.2‖^2/2)) : ℂ) • (1 : ℂ →L[ℂ] ℂ))
    fun_prop
  have hk := (RKHS.continuous_kernel_iff_continuous_kerFun W).mp h
  exact (ContinuousLinearMap.apply ℂ W v).continuous.comp hk

theorem gaussianHilbert_separable [SeparableSpace H] :
    SeparableSpace (GaussianHilbert (H:=H) c hc) := by
  let W := GaussianHilbert (H:=H) c hc
  let F (n : ℕ) := gaussianKernelVector c hc (denseSeq H n)
  let S := Submodule.span ℂ (range F)
  have hS (x : H) : gaussianKernelVector c hc x ∈ S.topologicalClosure := by
    change gaussianKernelVector c hc x ∈ (S.topologicalClosure : Set W)
    rw [Submodule.topologicalClosure_coe]
    exact map_mem_closure (continuous_gaussianKerFun c hc 1) (denseRange_denseSeq H x)
      (by rintro _ ⟨n,rfl⟩; exact Submodule.subset_span ⟨n,rfl⟩)
  have Key : Submodule.span ℂ {RKHS.kerFun W x v | (x) (v)} ≤ S.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,v,rfl⟩
    have he : RKHS.kerFun W x v=v • gaussianKernelVector c hc x := by
      change RKHS.kerFun W x v=v • RKHS.kerFun W x 1
      rw [← map_smul,smul_eq_mul,mul_one]
    rw [he]
    exact Submodule.smul_mem _ v (hS x)
  have h := ((countable_range F).isSeparable.span (R:=ℂ)).closure
  have hs : closure ((Submodule.span ℂ {RKHS.kerFun W x v | (x) (v)}) : Set W) ⊆
      S.topologicalClosure :=
    closure_minimal (fun _ hx => Key hx) (Submodule.isClosed_topologicalClosure S)
  rw [(gaussianKernelSpan_dense c hc).closure_eq] at hs
  have htop : S.topologicalClosure=⊤ := top_unique (fun x _ => hs (mem_univ x))
  rw [← Submodule.topologicalClosure_coe,htop,Submodule.top_coe] at h
  exact isSeparable_univ_iff.mp h

variable {G : Type*} [Group G] (A : AffineData H G)

def gaussianAffineRepresentation : G →* (GaussianHilbert (H:=H) c hc ≃ₗᵢ[ℂ] GaussianHilbert (H:=H) c hc) where
  toFun g := gaussianAffineOperator c hc (affineIsometry A g)
  map_one' := by rw [affineIsometry_one,gaussianAffineOperator_one]
  map_mul' g h := by rw [affineIsometry_mul,gaussianAffineOperator_comp]

variable [TopologicalSpace G]

theorem gaussianAffineRepresentation_continuous (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (u : GaussianHilbert (H:=H) c hc) :
    Continuous fun g => gaussianAffineRepresentation c hc A g u := by
  let W := GaussianHilbert (H:=H) c hc
  let U (g : G) (x : W) := gaussianAffineRepresentation c hc A g x
  apply Bost.KK.External.continuous_of_dense_isometric U
    (fun g => (gaussianAffineRepresentation c hc A g).isometry) (gaussianKernelSpan_dense c hc) _ u
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨y,v,rfl⟩ := hx
      have he : Continuous (fun g => affineIsometry A g y) := by
        simp only [affineIsometry_apply]
        exact (hlinear y).add hcocycle
      have h (g : G) : U g (RKHS.kerFun (GaussianHilbert (H:=H) c hc) y v) =
          RKHS.kerFun (GaussianHilbert (H:=H) c hc) (affineIsometry A g y) v :=
        gaussianAffineOperator_kerFun c hc (affineIsometry A g) y v
      rw [funext h]
      exact (continuous_gaussianKerFun c hc v).comp he
  | zero =>
      have h (g : G) : U g 0=0 := map_zero (gaussianAffineRepresentation c hc A g)
      rw [funext h]
      exact continuous_const
  | add x y _ _ hx hy =>
      have h (g : G) : U g (x+y)=U g x+U g y := map_add (gaussianAffineRepresentation c hc A g) x y
      rw [funext h]
      exact hx.add hy
  | smul r x _ hx =>
      have h (g : G) : U g (r • x)=r • U g x := map_smul (gaussianAffineRepresentation c hc A g) r x
      rw [funext h]
      exact (continuous_const : Continuous fun _ : G => r).smul hx

end Bost.Amenable.HigsonKasparov
