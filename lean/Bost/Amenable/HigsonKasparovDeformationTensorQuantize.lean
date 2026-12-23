module

public import Bost.Amenable.HigsonKasparovDeformationTensorL2
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set ContinuousLinearMap FourierTransform
open scoped ENNReal InnerProductSpace ZeroAtInfty BoundedContinuousFunction SchwartzMap ContDiff

namespace Bost.Amenable.HigsonKasparov.Deformation

def c0ExternalProduct {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C₀(X,ℂ))
    (g : C₀(Y,ℂ)) : C₀(X × Y,ℂ) where
  toFun z := f z.1*g z.2
  continuous_toFun := ((map_continuous f).comp continuous_fst).mul
    ((map_continuous g).comp continuous_snd)
  zero_at_infty' := by
    rw [← coprod_cocompact]
    refine tendsto_sup.2 ⟨?_,?_⟩
    · refine squeeze_zero_norm (a:=fun z : X × Y => ‖f z.1‖*‖g‖) (fun z => ?_) ?_
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (g.toBCF.norm_coe_le_norm _) (norm_nonneg _)
      · have h : Tendsto (fun z : X × Y => f z.1) (comap Prod.fst (cocompact X)) (𝓝 0) :=
          f.zero_at_infty'.comp tendsto_comap
        simpa only [norm_zero,zero_mul] using h.norm.mul_const ‖g‖
    · refine squeeze_zero_norm (a:=fun z : X × Y => ‖f‖*‖g z.2‖) (fun z => ?_) ?_
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (f.toBCF.norm_coe_le_norm _) (norm_nonneg _)
      · have h : Tendsto (fun z : X × Y => g z.2) (comap Prod.snd (cocompact Y)) (𝓝 0) :=
          g.zero_at_infty'.comp tendsto_comap
        simpa only [norm_zero,mul_zero] using h.norm.const_mul ‖f‖

theorem norm_c0ExternalProduct_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C₀(X,ℂ)) (g : C₀(Y,ℂ)) : ‖c0ExternalProduct f g‖≤‖f‖*‖g‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro z
  change ‖f z.1*g z.2‖≤_
  rw [norm_mul]
  exact mul_le_mul (f.toBCF.norm_coe_le_norm _) (g.toBCF.norm_coe_le_norm _) (norm_nonneg _)
    (norm_nonneg _)

variable {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : E ≃ₗᵢ[ℝ] WithLp 2 (V × W))

def splittingHomeomorph : E ≃ₜ V × W :=
  e.toHomeomorph.trans (WithLp.homeomorphProd 2 V W)

def c0Tensor (f : C₀(V,ℂ)) (g : C₀(W,ℂ)) : C₀(E,ℂ) :=
  (c0ExternalProduct f g).comp (splittingHomeomorph e).toCocompactMap

def boundedTensor (φ : V →ᵇ ℂ) (ψ : W →ᵇ ℂ) : E →ᵇ ℂ :=
  boundedOf (fun z => φ (e z).fst*ψ (e z).snd)
    ((φ.continuous.comp ((WithLp.fstL 2 ℝ V W).continuous.comp e.continuous)).mul
      (ψ.continuous.comp ((WithLp.sndL 2 ℝ V W).continuous.comp e.continuous)))
    (‖φ‖*‖ψ‖) fun z => by
      rw [norm_mul]
      exact mul_le_mul (φ.norm_coe_le_norm _) (ψ.norm_coe_le_norm _) (norm_nonneg _)
        (norm_nonneg _)

theorem quasiMeasurePreserving_splittingFst :
    QuasiMeasurePreserving (fun z => (e z).fst) volume volume :=
  (Measure.quasiMeasurePreserving_fst (μ:=(volume : Measure V))
    (ν:=(volume : Measure W))).comp (measurePreserving_splitting e).quasiMeasurePreserving

theorem quasiMeasurePreserving_splittingSnd :
    QuasiMeasurePreserving (fun z => (e z).snd) volume volume :=
  (Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure V))
    (ν:=(volume : Measure W))).comp (measurePreserving_splitting e).quasiMeasurePreserving

theorem operatorTensor_unique (A : Operators E) (S : Operators V) (T : Operators W)
    (h : ∀ f g, A (l2Tensor e (TensorHilbert.pure f g))=
      l2Tensor e (TensorHilbert.pure (S f) (T g))) : operatorTensor e S T=A := by
  let U := (l2Tensor e).toContinuousLinearEquiv.toContinuousLinearMap
  have he : (operatorTensor e S T).comp U=A.comp U :=
    TensorHilbert.ext_pure fun f g => (operatorTensor_pure e S T f g).trans (h f g).symm
  apply ContinuousLinearMap.ext
  intro x
  have hx := congrArg (fun L => L ((l2Tensor e).symm x)) he
  change operatorTensor e S T (l2Tensor e ((l2Tensor e).symm x))=
    A (l2Tensor e ((l2Tensor e).symm x)) at hx
  rwa [LinearIsometryEquiv.apply_symm_apply] at hx

theorem operatorTensor_mulOp (φ : V →ᵇ ℂ) (ψ : W →ᵇ ℂ) :
    operatorTensor e (mulOp φ) (mulOp ψ)=mulOp (boundedTensor e φ ψ) := by
  refine operatorTensor_unique e _ _ _ fun f g => ?_
  apply Lp.ext
  filter_upwards [mulOp_ae (boundedTensor e φ ψ) (l2Tensor e (TensorHilbert.pure f g)),
    l2Tensor_pure_ae e f g,l2Tensor_pure_ae e (mulOp φ f) (mulOp ψ g),
    (quasiMeasurePreserving_splittingFst e).ae (mulOp_ae φ f),
    (quasiMeasurePreserving_splittingSnd e).ae (mulOp_ae ψ g)] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅]
  change (φ (e z).fst*ψ (e z).snd)*(f (e z).fst*g (e z).snd)=
    (φ (e z).fst*f (e z).fst)*(ψ (e z).snd*g (e z).snd)
  ring

def fourierOperator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Operators E :=
  (fourierEquiv (E:=E)).toContinuousLinearEquiv.toContinuousLinearMap

theorem multiplier_eq_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (φ : E →ᵇ ℂ) :
    multiplier φ=star (fourierOperator E)*mulOp φ*fourierOperator E := by
  have h : star (fourierOperator E)=
      (fourierEquiv (E:=E)).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [star_eq_adjoint]
    exact LinearIsometryEquiv.adjoint_eq_symm (fourierEquiv (E:=E))
  rw [h]
  rfl

theorem schwartz_tensor_fourier (φ : 𝓢(V,ℂ)) (ψ : 𝓢(W,ℂ)) (H : 𝓢(E,ℂ))
    (hH : ∀ z, H z=φ (e z).fst*ψ (e z).snd) (ξ : E) :
    (𝓕 H : 𝓢(E,ℂ)) ξ=(𝓕 φ : 𝓢(V,ℂ)) (e ξ).fst*(𝓕 ψ : 𝓢(W,ℂ)) (e ξ).snd := by
  change 𝓕 (H : E → ℂ) ξ=𝓕 (φ : V → ℂ) (e ξ).fst*𝓕 (ψ : W → ℂ) (e ξ).snd
  rw [Real.fourier_eq,Real.fourier_eq,Real.fourier_eq,
    ← (measurePreserving_unsplitting e).integral_comp
      ((MeasurableEquiv.toLp 2 (V × W)).trans
        e.symm.toHomeomorph.toMeasurableEquiv).measurableEmbedding,
    ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change Real.fourierChar (-⟪e.symm (WithLp.toLp 2 p),ξ⟫_ℝ) • H (e.symm (WithLp.toLp 2 p))=
    (Real.fourierChar (-⟪p.1,(e ξ).fst⟫_ℝ) • φ p.1)*
      (Real.fourierChar (-⟪p.2,(e ξ).snd⟫_ℝ) • ψ p.2)
  have hi : ⟪e.symm (WithLp.toLp 2 p),ξ⟫_ℝ=⟪p.1,(e ξ).fst⟫_ℝ+⟪p.2,(e ξ).snd⟫_ℝ := by
    rw [← e.inner_map_map,e.apply_symm_apply,WithLp.prod_inner_apply]
    rfl
  rw [hH,e.apply_symm_apply,hi,neg_add,AddChar.map_add_eq_mul]
  simp only [Circle.smul_def,Circle.coe_mul,smul_eq_mul]
  change (Real.fourierChar (-⟪p.1,(e ξ).fst⟫_ℝ) : ℂ)*
    (Real.fourierChar (-⟪p.2,(e ξ).snd⟫_ℝ) : ℂ)*(φ p.1*ψ p.2)=_
  ring

theorem schwartz_tensor_toLp (φ : 𝓢(V,ℂ)) (ψ : 𝓢(W,ℂ)) (H : 𝓢(E,ℂ))
    (hH : ∀ z, H z=φ (e z).fst*ψ (e z).snd) :
    l2Tensor e (TensorHilbert.pure (φ.toLp 2) (ψ.toLp 2))=H.toLp 2 := by
  apply Lp.ext
  filter_upwards [l2Tensor_pure_ae e (φ.toLp 2 volume) (ψ.toLp 2 volume),H.coeFn_toLp 2 volume,
    (quasiMeasurePreserving_splittingFst e).ae (φ.coeFn_toLp 2 volume),
    (quasiMeasurePreserving_splittingSnd e).ae (ψ.coeFn_toLp 2 volume)] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,hH]

theorem operatorTensor_fourier :
    operatorTensor e (fourierOperator V) (fourierOperator W)=fourierOperator E := by
  let U := (l2Tensor e).toContinuousLinearEquiv.toContinuousLinearMap
  let s : Set (L2 V) := {f | ∃ g : V → ℂ, f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g}
  let t : Set (L2 W) := {f | ∃ g : W → ℂ, f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g}
  have hs : Dense (Submodule.span ℂ s : Set (L2 V)) :=
    (Lp.dense_hasCompactSupport_contDiff (F:=ℂ) (μ:=(volume : Measure V)) (p:=2)
      ENNReal.ofNat_ne_top).mono Submodule.subset_span
  have ht : Dense (Submodule.span ℂ t : Set (L2 W)) :=
    (Lp.dense_hasCompactSupport_contDiff (F:=ℂ) (μ:=(volume : Measure W)) (p:=2)
      ENNReal.ofNat_ne_top).mono Submodule.subset_span
  have he : (fourierOperator E).comp U=
      U.comp (TensorHilbert.tensorOp (fourierOperator V) (fourierOperator W)) := by
    refine ContinuousLinearMap.ext_on (TensorHilbert.dense_span_pure hs ht) ?_
    rintro _ ⟨⟨⟨f,g,hfg,hgc,hgd⟩,⟨u,v,huv,hvc,hvd⟩⟩,rfl⟩
    let φ : 𝓢(V,ℂ) := hgc.toSchwartzMap hgd
    let ψ : 𝓢(W,ℂ) := hvc.toSchwartzMap hvd
    have hf : f=φ.toLp 2 := Lp.ext (hfg.trans (φ.coeFn_toLp 2 volume).symm)
    have hu : u=ψ.toLp 2 := Lp.ext (huv.trans (ψ.coeFn_toLp 2 volume).symm)
    have hc : HasCompactSupport fun z : E => φ (e z).fst*ψ (e z).snd := by
      refine HasCompactSupport.intro
        (((hgc : IsCompact (tsupport g)).prod (hvc : IsCompact (tsupport v))).image
          (splittingHomeomorph e).symm.continuous) fun z hz => ?_
      by_contra h
      refine hz ⟨splittingHomeomorph e z,⟨subset_tsupport g ?_,subset_tsupport v ?_⟩,
        (splittingHomeomorph e).symm_apply_apply z⟩
      · exact left_ne_zero_of_mul h
      · exact right_ne_zero_of_mul h
    have hd : ContDiff ℝ ∞ fun z : E => φ (e z).fst*ψ (e z).snd :=
      (hgd.comp ((WithLp.fstL 2 ℝ V W).contDiff.comp e.toContinuousLinearEquiv.contDiff)).mul
        (hvd.comp ((WithLp.sndL 2 ℝ V W).contDiff.comp e.toContinuousLinearEquiv.contDiff))
    let H : 𝓢(E,ℂ) := hc.toSchwartzMap hd
    have h₁ : U (TensorHilbert.pure f u)=H.toLp 2 := by
      rw [hf,hu]
      exact schwartz_tensor_toLp e φ ψ H fun _ => rfl
    have h₂ : TensorHilbert.tensorOp (fourierOperator V) (fourierOperator W)
        (TensorHilbert.pure f u)=
        TensorHilbert.pure ((𝓕 φ : 𝓢(V,ℂ)).toLp 2) ((𝓕 ψ : 𝓢(W,ℂ)).toLp 2) := by
      rw [TensorHilbert.tensorOp_pure,hf,hu]
      exact congrArg₂ TensorHilbert.pure (SchwartzMap.toLp_fourier_eq φ)
        (SchwartzMap.toLp_fourier_eq ψ)
    change fourierOperator E (U (TensorHilbert.pure f u))=
      U (TensorHilbert.tensorOp (fourierOperator V) (fourierOperator W) (TensorHilbert.pure f u))
    rw [h₁,h₂]
    refine (SchwartzMap.toLp_fourier_eq H).trans (Eq.symm ?_)
    exact schwartz_tensor_toLp e (𝓕 φ) (𝓕 ψ) (𝓕 H)
      (schwartz_tensor_fourier e φ ψ H fun _ => rfl)
  refine operatorTensor_unique e _ _ _ fun f g => ?_
  have h := congrArg (fun L => L (TensorHilbert.pure f g)) he
  change fourierOperator E (l2Tensor e (TensorHilbert.pure f g))=
    l2Tensor e (TensorHilbert.tensorOp (fourierOperator V) (fourierOperator W)
      (TensorHilbert.pure f g)) at h
  rwa [TensorHilbert.tensorOp_pure] at h

theorem operatorTensor_multiplier (φ : V →ᵇ ℂ) (ψ : W →ᵇ ℂ) :
    operatorTensor e (multiplier φ) (multiplier ψ)=multiplier (boundedTensor e φ ψ) := by
  rw [multiplier_eq_conj,multiplier_eq_conj,multiplier_eq_conj,operatorTensor_mul,
    operatorTensor_mul,operatorTensor_star,operatorTensor_mulOp,operatorTensor_fourier]

theorem operatorTensor_quantize (f g : C₀(V,ℂ)) (h i : C₀(W,ℂ)) (a : ℝ) :
    operatorTensor e (quantizeElementary f g a) (quantizeElementary h i a)=
      quantizeElementary (c0Tensor e f h) (c0Tensor e g i) a := by
  rw [quantizeElementary,quantizeElementary,quantizeElementary,operatorTensor_mul,
    operatorTensor_mulOp,operatorTensor_multiplier]
  congr 2
  apply BoundedContinuousFunction.ext
  intro z
  change g (a • (e z).fst)*i (a • (e z).snd)=g (e (a • z)).fst*i (e (a • z)).snd
  have ha : e (a • z)=a • e z := e.toLinearEquiv.map_smul a z
  rw [ha]
  rfl

end Bost.Amenable.HigsonKasparov.Deformation
