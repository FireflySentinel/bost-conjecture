module

public import Bost.Amenable.HigsonKasparovDiagonalTensor
public import Bost.Amenable.HigsonKasparovFockSplitNaturality
public import Bost.Amenable.HigsonKasparovTwist
public import Bost.Amenable.HigsonKasparovDeformationCoefficients

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open TensorHilbert FockSpace

theorem secondQuantizationEquiv_translation {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] (U : H ≃ₗᵢ[ℝ] H')
    (b : H) (ξ : Fock H) :
    secondQuantizationEquiv U (translation b ξ)=translation (U b) (secondQuantizationEquiv U ξ) := by
  have h : (secondQuantizationEquiv U).toLinearIsometry.toContinuousLinearMap.comp
      (translation b).toLinearIsometry.toContinuousLinearMap=
      (translation (U b)).toLinearIsometry.toContinuousLinearMap.comp
        (secondQuantizationEquiv U).toLinearIsometry.toContinuousLinearMap := by
    refine coherent_ext fun l a v => ?_
    change secondQuantization U.toLinearIsometry (translation b (coherent a v))=
      translation (U b) (secondQuantization U.toLinearIsometry (coherent a v))
    rw [translation_coherent,secondQuantization_coherent,secondQuantization_coherent,
      translation_coherent]
    change coherent (U (a+b)) _=coherent (U a+U b) _
    rw [map_add]
  exact congrArg (fun T : Fock H →L[ℂ] Fock H' => T ξ) h

theorem twist_tensorCongr {E E' F F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    (π : E ≃ₗᵢ[ℝ] E') (T : Fock F ≃ₗᵢ[ℂ] Fock F')
    (hT : ∀ ξ,T (parity F ξ)=parity F' (T ξ)) (z : TensorFock E F) :
    twist E' F' (tensorCongr (secondQuantizationEquiv π) T z)=
      tensorCongr (secondQuantizationEquiv π) T (twist E F z) := by
  have h : (twistOp E' F').comp
      (tensorCongr (secondQuantizationEquiv π) T).toLinearIsometry.toContinuousLinearMap=
      (tensorCongr (secondQuantizationEquiv π) T).toLinearIsometry.toContinuousLinearMap.comp
        (twistOp E F) := by
    refine ext_pure fun a b => ?_
    change twistOp E' F' (tensorCongr (secondQuantizationEquiv π) T (TensorHilbert.pure a b))=
      tensorCongr (secondQuantizationEquiv π) T (twistOp E F (TensorHilbert.pure a b))
    have hP : parity E' (secondQuantizationEquiv π a)=secondQuantizationEquiv π (parity E a) :=
      (parity_secondQuantization π a).symm
    rw [tensorCongr_pure,twistOp_pure,twistOp_pure,map_add,tensorCongr_pure,tensorCongr_pure,hP,
      ← hT,map_smul,map_smul,map_add,map_sub]
  exact congrArg (fun S : TensorFock E F →L[ℂ] TensorFock E' F' => S z) h

theorem spectralOp_tensorCongr {H₁ H₂ H₃ H₄ ι B B' : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄] [CompleteSpace H₄]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B']
    (U : H₁ ≃ₗᵢ[ℂ] H₃) (V : H₂ ≃ₗᵢ[ℂ] H₄) (e : HilbertBasis ι ℂ H₁) (e' : HilbertBasis ι ℂ H₃)
    (he : ∀ i,e' i=U (e i)) (ρ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (ρ' : B' →⋆ₙₐ[ℂ] (H₄ →L[ℂ] H₄))
    (w : ι → ℝ) (z : C₀(ℝ,B)) (z' : C₀(ℝ,B'))
    (hρ : ∀ s v,ρ' (z' s) (V v)=V (ρ (z s) v)) (y : TensorCompletion H₁ H₂) :
    spectralOp e' ρ' w z' (tensorCongr U V y)=tensorCongr U V (spectralOp e ρ w z y) := by
  have h : (spectralOp e' ρ' w z').comp
      (tensorCongr U V).toLinearIsometry.toContinuousLinearMap=
      (tensorCongr U V).toLinearIsometry.toContinuousLinearMap.comp (spectralOp e ρ w z) := by
    refine ext_leg e fun i b => ?_
    change spectralOp e' ρ' w z' (tensorCongr U V (TensorHilbert.pure (e i) b))=
      tensorCongr U V (spectralOp e ρ w z (TensorHilbert.pure (e i) b))
    rw [tensorCongr_pure,spectralOp_pure,tensorCongr_pure,← he,spectralOp_pure,hρ]
  exact congrArg (fun S : TensorCompletion H₁ H₂ →L[ℂ] TensorCompletion H₃ H₄ => S y) h

theorem tendsto_norm_of_elementary {M V α : Type*} [NonUnitalCStarAlgebra M]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {l : Filter α} (T : α → C₀(ℝ,M) →ₗ[ℂ] V) (C : ℝ)
    (hC : 0 ≤ C) (hT : ∀ a y,‖T a y‖ ≤ C*‖y‖)
    (h : ∀ (g : C₀(ℝ,ℂ)) (b : M),
      Tendsto (fun a => ‖T a (Bost.Analytic.scalarCoefficientSection (𝕜:=ℂ) g b)‖) l (𝓝 0))
    (y : C₀(ℝ,M)) : Tendsto (fun a => ‖T a y‖) l (𝓝 0) := by
  let S : Submodule ℂ C₀(ℝ,M) :=
    { carrier := {y | Tendsto (fun a => ‖T a y‖) l (𝓝 0)}
      zero_mem' := by
        change Tendsto (fun a => ‖T a 0‖) l (𝓝 0)
        simp only [map_zero,norm_zero]
        exact tendsto_const_nhds
      add_mem' := fun {x y} hx hy => by
        refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) (by simpa using hx.add hy)
        rw [map_add]
        exact norm_add_le _ _
      smul_mem' := fun c x hx => by
        change Tendsto (fun a => ‖T a (c • x)‖) l (𝓝 0)
        simp only [map_smul,norm_smul]
        simpa using hx.const_mul ‖c‖ }
  have hr : range (Bost.Analytic.c0CoefficientTensor (𝕜:=ℂ) (X:=ℝ) (V:=M)) ⊆
      (S : Set C₀(ℝ,M)) := by
    rintro _ ⟨u,rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul g b =>
      rw [Bost.Analytic.c0CoefficientTensor_tmul]
      exact h g b
    | add x z hx hz =>
      rw [map_add]
      exact S.add_mem hx hz
  have hy : y ∈ closure (S : Set C₀(ℝ,M)) :=
    closure_mono hr (Bost.Analytic.denseRange_c0CoefficientTensor (𝕜:=ℂ) (X:=ℝ) (V:=M) y)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hC1 : 0<C+1 := by linarith
  obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp hy (ε/(2*(C+1))) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp hx (ε/2) (by positivity)] with a ha
  rw [dist_zero_right,norm_norm] at ha ⊢
  have h₁ : ‖T a y‖ ≤ ‖T a (y-x)‖+‖T a x‖ := by
    rw [map_sub]
    exact norm_le_norm_sub_add _ _
  have h₂ : ‖T a (y-x)‖ ≤ ε/2 := by
    refine (hT a _).trans ?_
    rw [← dist_eq_norm]
    calc
      C*dist y x ≤ (C+1)*(ε/(2*(C+1))) := mul_le_mul (by linarith) hd.le dist_nonneg hC1.le
      _=ε/2 := by field_simp
  linarith

theorem tendsto_spectralField_sub {H₁ H₂ M B α : Type*} {ι κ : α → Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NonUnitalCStarAlgebra M] [NonUnitalCStarAlgebra B]
    {l : Filter α} (ρ : α → B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂))
    (φ₁ φ₂ : α → C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] C₀(ℝ,H₁ →L[ℂ] H₁))
    (e₁ : ∀ a,ℝ → HilbertBasis (ι a) ℂ H₁) (e₂ : ∀ a,ℝ → HilbertBasis (κ a) ℂ H₁)
    (w₁ : ∀ a,ℝ → ι a → ℝ) (w₂ : ∀ a,ℝ → κ a → ℝ)
    (h₁ : ∀ a x g j,φ₁ a g x (e₁ a x j)=g (w₁ a x j) • e₁ a x j)
    (h₂ : ∀ a x g j,φ₂ a g x (e₂ a x j)=g (w₂ a x j) • e₂ a x j)
    (hφ : ∀ g,Tendsto (fun a => ‖φ₁ a g-φ₂ a g‖) l (𝓝 0))
    (Ψ : α → C₀(ℝ,M) →⋆ₙₐ[ℂ] C₀(ℝ,B)) (ψ : α → M →⋆ₙₐ[ℂ] B)
    (hΨ : ∀ a g b,Ψ a (Bost.Analytic.scalarCoefficientSection (𝕜:=ℂ) g b)=
      Bost.Analytic.scalarCoefficientSection (𝕜:=ℂ) g (ψ a b))
    (y : C₀(ℝ,M)) :
    Tendsto (fun a => ‖spectralField (ρ a) (φ₁ a) (e₁ a) (w₁ a) (h₁ a) (Ψ a y)-
      spectralField (ρ a) (φ₂ a) (e₂ a) (w₂ a) (h₂ a) (Ψ a y)‖) l (𝓝 0) := by
  let T (a : α) : C₀(ℝ,M) →ₗ[ℂ] C₀(ℝ,TensorCompletion H₁ H₂ →L[ℂ] TensorCompletion H₁ H₂) :=
    { toFun := fun y => spectralField (ρ a) (φ₁ a) (e₁ a) (w₁ a) (h₁ a) (Ψ a y)-
        spectralField (ρ a) (φ₂ a) (e₂ a) (w₂ a) (h₂ a) (Ψ a y)
      map_add' := fun x z => by
        rw [map_add,map_add,map_add]
        abel
      map_smul' := fun c x => by
        rw [map_smul,map_smul,map_smul,RingHom.id_apply,smul_sub] }
  have hΨn (a : α) (y : C₀(ℝ,M)) : ‖Ψ a y‖ ≤ ‖y‖ := NonUnitalStarAlgHom.norm_apply_le (Ψ a) y
  refine tendsto_norm_of_elementary T 2 zero_le_two (fun a y => ?_) (fun g b => ?_) y
  · refine (norm_sub_le _ _).trans ?_
    have h₃ := (norm_spectralField_le (ρ a) (φ₁ a) (e₁ a) (w₁ a) (h₁ a) (Ψ a y)).trans (hΨn a y)
    have h₄ := (norm_spectralField_le (ρ a) (φ₂ a) (e₂ a) (w₂ a) (h₂ a) (Ψ a y)).trans (hΨn a y)
    linarith
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_)
      (by simpa using (hφ g).mul_const ‖b‖)
    change ‖spectralField (ρ a) (φ₁ a) (e₁ a) (w₁ a) (h₁ a) (Ψ a _)-
      spectralField (ρ a) (φ₂ a) (e₂ a) (w₂ a) (h₂ a) (Ψ a _)‖ ≤ _
    rw [hΨ,← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun s => ?_
    change ‖spectralField (ρ a) (φ₁ a) (e₁ a) (w₁ a) (h₁ a)
        (Bost.Analytic.scalarCoefficientSection (𝕜:=ℂ) g (ψ a b)) s-
      spectralField (ρ a) (φ₂ a) (e₂ a) (w₂ a) (h₂ a)
        (Bost.Analytic.scalarCoefficientSection (𝕜:=ℂ) g (ψ a b)) s‖ ≤ _
    rw [spectralField_tensor,spectralField_tensor]
    have hs : tensorOp (φ₁ a g s) (ρ a (ψ a b))-tensorOp (φ₂ a g s) (ρ a (ψ a b))=
        tensorOp (φ₁ a g s-φ₂ a g s) (ρ a (ψ a b)) := by
      refine ext_pure fun u v => ?_
      rw [sub_apply,tensorOp_pure,tensorOp_pure,tensorOp_pure,sub_apply,sub_eq_add_neg,
        sub_eq_add_neg,pure_add_left,← neg_one_smul ℂ (φ₂ a g s u),pure_smul_left,neg_one_smul]
    rw [hs]
    refine (norm_tensorOp_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
    · have h₅ := (φ₁ a g-φ₂ a g).toBCF.norm_coe_le_norm s
      rwa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h₅
    · exact (NonUnitalStarAlgHom.norm_apply_le (ρ a) _).trans
        (NonUnitalStarAlgHom.norm_apply_le (ψ a) b)

end Bost.Amenable.HigsonKasparov
