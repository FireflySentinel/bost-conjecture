module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.LinearMapCompletion

@[expose] public noncomputable section

open Set UniformSpace ContinuousLinearMap
open scoped InnerProductSpace TensorProduct

namespace Bost.Amenable.HigsonKasparov.TensorHilbert

variable (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℂ H₂]

def TensorCompletion := Completion (H₁ ⊗[ℂ] H₂)

instance : NormedAddCommGroup (TensorCompletion H₁ H₂) :=
  inferInstanceAs (NormedAddCommGroup (Completion (H₁ ⊗[ℂ] H₂)))

instance : InnerProductSpace ℂ (TensorCompletion H₁ H₂) :=
  inferInstanceAs (InnerProductSpace ℂ (Completion (H₁ ⊗[ℂ] H₂)))

instance : CompleteSpace (TensorCompletion H₁ H₂) :=
  inferInstanceAs (CompleteSpace (Completion (H₁ ⊗[ℂ] H₂)))

variable {H₁ H₂}

def embed : H₁ ⊗[ℂ] H₂ →ₗᵢ[ℂ] TensorCompletion H₁ H₂ :=
  (Completion.toComplₗᵢ : H₁ ⊗[ℂ] H₂ →ₗᵢ[ℂ] Completion (H₁ ⊗[ℂ] H₂))

theorem denseRange_embed : DenseRange (embed : H₁ ⊗[ℂ] H₂ → TensorCompletion H₁ H₂) :=
  Completion.denseRange_coe (α:=H₁ ⊗[ℂ] H₂)

def pure (a : H₁) (b : H₂) : TensorCompletion H₁ H₂ := embed (a ⊗ₜ[ℂ] b)

theorem inner_pure (a a' : H₁) (b b' : H₂) : ⟪pure a b,pure a' b'⟫_ℂ=⟪a,a'⟫_ℂ*⟪b,b'⟫_ℂ := by
  rw [pure,pure,LinearIsometry.inner_map_map,TensorProduct.inner_tmul]

theorem norm_pure (a : H₁) (b : H₂) : ‖pure a b‖=‖a‖*‖b‖ := by
  rw [pure,LinearIsometry.norm_map,TensorProduct.norm_tmul]

theorem pure_add_left (a a' : H₁) (b : H₂) : pure (a+a') b=pure a b+pure a' b := by
  rw [pure,TensorProduct.add_tmul,map_add,pure,pure]

theorem pure_add_right (a : H₁) (b b' : H₂) : pure a (b+b')=pure a b+pure a b' := by
  rw [pure,TensorProduct.tmul_add,map_add,pure,pure]

theorem pure_smul_left (c : ℂ) (a : H₁) (b : H₂) : pure (c • a) b=c • pure a b := by
  rw [pure,← TensorProduct.smul_tmul',map_smul,pure]

theorem pure_smul_right (c : ℂ) (a : H₁) (b : H₂) : pure a (c • b)=c • pure a b := by
  rw [pure,TensorProduct.tmul_smul,map_smul,pure]

theorem pure_zero_left (b : H₂) : pure (0:H₁) b=0 := by
  rw [pure,TensorProduct.zero_tmul,map_zero]

theorem pure_zero_right (a : H₁) : pure a (0:H₂)=0 := by
  rw [pure,TensorProduct.tmul_zero,map_zero]

theorem continuous_pure : Continuous fun x : H₁ × H₂ => pure x.1 x.2 := by
  refine (embed (H₁:=H₁) (H₂:=H₂)).continuous.comp ?_
  exact ((TensorProduct.mkL ℂ H₁ H₂).continuous.comp continuous_fst).clm_apply continuous_snd

theorem induction_pure {M : Submodule ℂ (TensorCompletion H₁ H₂)}
    (hM : IsClosed (M : Set (TensorCompletion H₁ H₂))) (h : ∀ a b,pure a b ∈ M)
    (z : TensorCompletion H₁ H₂) : z ∈ M := by
  have h₀ (x : H₁ ⊗[ℂ] H₂) : embed x ∈ M := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => exact h a b
    | add x y hx hy =>
      rw [map_add]
      exact M.add_mem hx hy
  have hs : range (embed : H₁ ⊗[ℂ] H₂ → TensorCompletion H₁ H₂) ⊆ M := by
    rintro _ ⟨x,rfl⟩
    exact h₀ x
  exact hM.closure_subset_iff.mpr hs (denseRange_embed z)

theorem dense_span_pure {s : Set H₁} {t : Set H₂}
    (hs : Dense (Submodule.span ℂ s : Set H₁)) (ht : Dense (Submodule.span ℂ t : Set H₂)) :
    Dense (Submodule.span ℂ (range fun a : s × t => pure a.1.val a.2.val) :
      Set (TensorCompletion H₁ H₂)) := by
  let M := (Submodule.span ℂ (range fun a : s × t => pure a.1.val a.2.val)).topologicalClosure
  have hM : IsClosed (M : Set (TensorCompletion H₁ H₂)) := Submodule.isClosed_topologicalClosure _
  have h₀ (a : s) (b : t) : pure a.val b.val ∈ M :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(a,b),rfl⟩)
  have h₁ (a : s) (b : H₂) : pure a.val b ∈ M := by
    have hc : IsClosed {b : H₂ | pure a.val b ∈ M} :=
      hM.preimage (continuous_pure.comp (continuous_const.prodMk continuous_id))
    have hsub : (Submodule.span ℂ t : Set H₂) ⊆ {b : H₂ | pure a.val b ∈ M} := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem b hb => exact h₀ a ⟨b,hb⟩
      | zero =>
        change pure a.val 0 ∈ M
        rw [pure_zero_right]
        exact M.zero_mem
      | add x y _ _ hx hy =>
        change pure a.val (x+y) ∈ M
        rw [pure_add_right]
        exact M.add_mem hx hy
      | smul c x _ hx =>
        change pure a.val (c • x) ∈ M
        rw [pure_smul_right]
        exact M.smul_mem c hx
    exact hc.closure_subset_iff.mpr hsub (ht b)
  have h₂ (a : H₁) (b : H₂) : pure a b ∈ M := by
    have hc : IsClosed {a : H₁ | pure a b ∈ M} :=
      hM.preimage (continuous_pure.comp (continuous_id.prodMk continuous_const))
    have hsub : (Submodule.span ℂ s : Set H₁) ⊆ {a : H₁ | pure a b ∈ M} := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a ha => exact h₁ ⟨a,ha⟩ b
      | zero =>
        change pure 0 b ∈ M
        rw [pure_zero_left]
        exact M.zero_mem
      | add x y _ _ hx hy =>
        change pure (x+y) b ∈ M
        rw [pure_add_left]
        exact M.add_mem hx hy
      | smul c x _ hx =>
        change pure (c • x) b ∈ M
        rw [pure_smul_left]
        exact M.smul_mem c hx
    exact hc.closure_subset_iff.mpr hsub (hs a)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,eq_top_iff]
  intro z _
  exact induction_pure hM h₂ z

theorem ext_pure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S T : TensorCompletion H₁ H₂ →L[ℂ] F} (h : ∀ a b,S (pure a b)=T (pure a b)) : S=T := by
  apply ContinuousLinearMap.ext
  intro z
  have hM : IsClosed (LinearMap.eqLocus (S : TensorCompletion H₁ H₂ →ₗ[ℂ] F)
      (T : TensorCompletion H₁ H₂ →ₗ[ℂ] F) : Set (TensorCompletion H₁ H₂)) :=
    isClosed_eq S.continuous T.continuous
  exact induction_pure hM h z

def liftDense {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : H₁ ⊗[ℂ] H₂ →L[ℂ] F) : TensorCompletion H₁ H₂ →L[ℂ] F :=
  f.extend (embed (H₁:=H₁) (H₂:=H₂)).toContinuousLinearMap

theorem liftDense_embed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : H₁ ⊗[ℂ] H₂ →L[ℂ] F) (x : H₁ ⊗[ℂ] H₂) : liftDense f (embed x)=f x :=
  f.extend_eq denseRange_embed (embed (H₁:=H₁) (H₂:=H₂)).isometry.isUniformInducing x

def tensorOp (S : H₁ →L[ℂ] H₁) (T : H₂ →L[ℂ] H₂) :
    TensorCompletion H₁ H₂ →L[ℂ] TensorCompletion H₁ H₂ :=
  liftDense ((embed (H₁:=H₁) (H₂:=H₂)).toContinuousLinearMap.comp (TensorProduct.mapL S T))

theorem tensorOp_embed (S : H₁ →L[ℂ] H₁) (T : H₂ →L[ℂ] H₂) (x : H₁ ⊗[ℂ] H₂) :
    tensorOp S T (embed x)=embed (TensorProduct.mapL S T x) :=
  liftDense_embed _ x

theorem tensorOp_pure (S : H₁ →L[ℂ] H₁) (T : H₂ →L[ℂ] H₂) (a : H₁) (b : H₂) :
    tensorOp S T (pure a b)=pure (S a) (T b) := by
  rw [pure,tensorOp_embed,TensorProduct.mapL_apply,TensorProduct.map_tmul,pure]
  rfl

theorem norm_tensorOp_le (S : H₁ →L[ℂ] H₁) (T : H₂ →L[ℂ] H₂) : ‖tensorOp S T‖ ≤ ‖S‖*‖T‖ := by
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  refine denseRange_embed.induction_on z (isClosed_le (tensorOp S T).continuous.norm
    (continuous_const.mul continuous_norm)) fun x => ?_
  rw [tensorOp_embed,LinearIsometry.norm_map,LinearIsometry.norm_map]
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (TensorProduct.norm_mapL_le S T)
    (norm_nonneg _))

theorem tensorOp_mul (S S' : H₁ →L[ℂ] H₁) (T T' : H₂ →L[ℂ] H₂) :
    tensorOp (S*S') (T*T')=tensorOp S T*tensorOp S' T' :=
  ext_pure fun a b => by
    rw [mul_apply_eq_comp,tensorOp_pure,tensorOp_pure,tensorOp_pure]
    rfl

theorem tensorOp_add_left (S S' : H₁ →L[ℂ] H₁) (T : H₂ →L[ℂ] H₂) :
    tensorOp (S+S') T=tensorOp S T+tensorOp S' T :=
  ext_pure fun a b => by
    rw [_root_.add_apply,tensorOp_pure,tensorOp_pure,tensorOp_pure,
      _root_.add_apply,pure_add_left]

theorem tensorOp_sub_left (S S' : H₁ →L[ℂ] H₁) (T : H₂ →L[ℂ] H₂) :
    tensorOp (S-S') T=tensorOp S T-tensorOp S' T := by
  rw [eq_sub_iff_add_eq,← tensorOp_add_left,sub_add_cancel]

theorem norm_tensorOp_sub_le (S S' : H₁ →L[ℂ] H₁) (T T' : H₂ →L[ℂ] H₂) :
    ‖tensorOp S T-tensorOp S' T'‖ ≤ ‖S-S'‖*‖T‖+‖S'‖*‖T-T'‖ := by
  have h : tensorOp S T-tensorOp S' T'=tensorOp (S-S') T+tensorOp S' (T-T') := by
    refine ext_pure fun u v => ?_
    have h₁ : pure (S u-S' u) (T v)=pure (S u) (T v)-pure (S' u) (T v) := by
      rw [sub_eq_add_neg,pure_add_left,← neg_one_smul ℂ (S' u),pure_smul_left,neg_one_smul,
        sub_eq_add_neg]
    have h₂ : pure (S' u) (T v-T' v)=pure (S' u) (T v)-pure (S' u) (T' v) := by
      rw [sub_eq_add_neg,pure_add_right,← neg_one_smul ℂ (T' v),pure_smul_right,neg_one_smul,
        sub_eq_add_neg]
    rw [_root_.sub_apply,_root_.add_apply,tensorOp_pure,tensorOp_pure,tensorOp_pure,
      tensorOp_pure,_root_.sub_apply,_root_.sub_apply,h₁,h₂]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_tensorOp_le _ _) (norm_tensorOp_le _ _))

end Bost.Amenable.HigsonKasparov.TensorHilbert
