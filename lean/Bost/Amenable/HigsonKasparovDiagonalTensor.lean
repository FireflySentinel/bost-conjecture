module

public import Bost.Analytic.C0CoefficientTensor
public import Bost.Amenable.HigsonKasparovTensorCompletion
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace TensorProduct ZeroAtInfty ENNReal

namespace Bost.Amenable.HigsonKasparov.TensorHilbert

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℂ H₂]

section

variable {ι : Type*} [CompleteSpace H₂] (e : HilbertBasis ι ℂ H₁)

def leg (i : ι) : H₂ →ₗᵢ[ℂ] TensorCompletion H₁ H₂ where
  toFun b := pure (e i) b
  map_add' := pure_add_right _
  map_smul' c b := pure_smul_right c _ b
  norm_map' b := by
    change ‖pure (e i) b‖=‖b‖
    rw [norm_pure,e.orthonormal.1 i,one_mul]

omit [CompleteSpace H₂] in
theorem leg_apply (i : ι) (b : H₂) : leg e i b=pure (e i) b := rfl

omit [CompleteSpace H₂] in
theorem orthogonalFamily_leg : OrthogonalFamily ℂ (fun _ : ι => H₂) (leg e) := by
  intro i j hij a b
  rw [leg_apply,leg_apply,inner_pure,e.orthonormal.2 hij,zero_mul]

theorem isHilbertSum_leg : IsHilbertSum ℂ (fun _ : ι => H₂) (leg e) := by
  refine IsHilbertSum.mk (orthogonalFamily_leg e) ?_
  let M := (⨆ i,LinearMap.range (leg (H₂:=H₂) e i).toLinearMap).topologicalClosure
  have hM : IsClosed (M : Set (TensorCompletion H₁ H₂)) := Submodule.isClosed_topologicalClosure _
  have h₀ (i : ι) (b : H₂) : pure (e i) b ∈ M :=
    Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem i (LinearMap.mem_range.mpr ⟨b,rfl⟩))
  have h₁ (a : H₁) (b : H₂) : pure a b ∈ M := by
    let f : H₁ →ₗ[ℂ] TensorCompletion H₁ H₂ :=
      { toFun := fun a => pure a b
        map_add' := fun x y => pure_add_left x y b
        map_smul' := fun c x => pure_smul_left c x b }
    have hf : Continuous f := by
      refine AddMonoidHomClass.continuous_of_bound f ‖b‖ fun a => ?_
      change ‖pure a b‖ ≤ ‖b‖*‖a‖
      rw [norm_pure,mul_comm]
    have hc : IsClosed {a : H₁ | f a ∈ M} := hM.preimage hf
    have hsub : (Submodule.span ℂ (range e) : Set H₁) ⊆ {a : H₁ | f a ∈ M} := by
      have h : Submodule.span ℂ (range e) ≤ M.comap f := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i,rfl⟩
        exact h₀ i b
      exact h
    have hd : Dense (Submodule.span ℂ (range e) : Set H₁) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top]
      exact e.dense_span
    exact hc.closure_subset_iff.mpr hsub (hd a)
  intro z _
  exact induction_pure hM h₁ z

def legEquiv : TensorCompletion H₁ H₂ ≃ₗᵢ[ℂ] lp (fun _ : ι => H₂) 2 :=
  (isHilbertSum_leg e).linearIsometryEquiv

theorem legEquiv_symm_single [DecidableEq ι] (i : ι) (b : H₂) :
    (legEquiv e).symm (lp.single 2 i b)=pure (e i) b :=
  (isHilbertSum_leg e).linearIsometryEquiv_symm_apply_single b

theorem legEquiv_pure [DecidableEq ι] (i : ι) (b : H₂) :
    legEquiv e (pure (e i) b)=lp.single 2 i b := by
  rw [← legEquiv_symm_single e i b,LinearIsometryEquiv.apply_symm_apply]

omit [CompleteSpace H₂] in
theorem ext_leg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S T : TensorCompletion H₁ H₂ →L[ℂ] F} (h : ∀ i b,S (pure (e i) b)=T (pure (e i) b)) : S=T := by
  refine ext_pure fun a b => ?_
  have hd : Dense (Submodule.span ℂ (range e) : Set H₁) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact e.dense_span
  let f (U : TensorCompletion H₁ H₂ →L[ℂ] F) : H₁ →L[ℂ] F :=
    LinearMap.mkContinuous
      { toFun := fun a => U (pure a b)
        map_add' := fun x y => by rw [pure_add_left,map_add]
        map_smul' := fun c x => by rw [pure_smul_left,map_smul,RingHom.id_apply] }
      (‖U‖*‖b‖) fun a => by
        refine (le_opNorm _ _).trans_eq ?_
        rw [norm_pure]
        ring
  have hf : f S=f T := by
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨i,rfl⟩
    exact h i b
  exact congrArg (fun U : H₁ →L[ℂ] F => U a) hf

omit [CompleteSpace H₂] in
theorem memℓp_diagonal (T : ι → H₂ →L[ℂ] H₂) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i,‖T i‖ ≤ C)
    (f : lp (fun _ : ι => H₂) 2) : Memℓp (fun i => T i (f i)) 2 := by
  refine memℓp_gen ?_
  have hf := (lp.memℓp f).summable (show 0<(2:ℝ≥0∞).toReal by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
    (hf.mul_left (C^(2:ℝ≥0∞).toReal))
  rw [← Real.mul_rpow hC (norm_nonneg _)]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))

def lpDiagonal (T : ι → H₂ →L[ℂ] H₂) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i,‖T i‖ ≤ C) :
    lp (fun _ : ι => H₂) 2 →L[ℂ] lp (fun _ : ι => H₂) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => T i (f i),memℓp_diagonal T hC hT f⟩
      map_add' := fun f g => by
        ext i
        change T i (f i+g i)=T i (f i)+T i (g i)
        rw [map_add]
      map_smul' := fun c f => by
        ext i
        change T i (c • f i)=c • T i (f i)
        rw [map_smul] }
    C fun f => by
      refine lp.norm_le_of_tsum_le (by norm_num) (mul_nonneg hC (norm_nonneg _)) ?_
      have hf := (lp.memℓp f).summable (show 0<(2:ℝ≥0∞).toReal by norm_num)
      rw [Real.mul_rpow hC (norm_nonneg _),lp.norm_rpow_eq_tsum (by norm_num) f,← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun i => ?_)
        ((memℓp_diagonal T hC hT f).summable (by norm_num)) (hf.mul_left _)
      change ‖T i (f i)‖^(2:ℝ≥0∞).toReal ≤ _
      rw [← Real.mul_rpow hC (norm_nonneg _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
      exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))

omit [CompleteSpace H₂] in
theorem lpDiagonal_apply (T : ι → H₂ →L[ℂ] H₂) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i,‖T i‖ ≤ C)
    (f : lp (fun _ : ι => H₂) 2) (i : ι) : lpDiagonal T hC hT f i=T i (f i) := rfl

def diagonalOp (T : ι → H₂ →L[ℂ] H₂) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i,‖T i‖ ≤ C) :
    TensorCompletion H₁ H₂ →L[ℂ] TensorCompletion H₁ H₂ :=
  (legEquiv e).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((lpDiagonal T hC hT).comp (legEquiv e).toLinearIsometry.toContinuousLinearMap)

theorem diagonalOp_pure (T : ι → H₂ →L[ℂ] H₂) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i,‖T i‖ ≤ C) (i : ι)
    (b : H₂) : diagonalOp e T hC hT (pure (e i) b)=pure (e i) (T i b) := by
  classical
  have h : lpDiagonal T hC hT (lp.single 2 i b)=lp.single 2 i (T i b) := by
    apply lp.ext
    funext j
    rw [lpDiagonal_apply,lp.single_apply,lp.single_apply]
    by_cases h : j=i
    · subst h
      rw [Pi.single_eq_same,Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]
  change (legEquiv e).symm (lpDiagonal T hC hT (legEquiv e (pure (e i) b)))=_
  rw [legEquiv_pure,h,legEquiv_symm_single]

theorem norm_diagonalOp_le (T : ι → H₂ →L[ℂ] H₂) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i,‖T i‖ ≤ C) :
    ‖diagonalOp e T hC hT‖ ≤ C := by
  refine opNorm_le_bound _ hC fun z => ?_
  change ‖(legEquiv e).symm (lpDiagonal T hC hT (legEquiv e z))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,← (legEquiv e).norm_map z]
  refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact LinearMap.mkContinuous_norm_le _ hC _

end

section

variable {ι : Type*} [CompleteSpace H₁] [CompleteSpace H₂] (e : HilbertBasis ι ℂ H₁)
  {B : Type*} [NonUnitalCStarAlgebra B] (ρ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (w : ι → ℝ)

theorem norm_coefficient_le (z : C₀(ℝ,B)) (i : ι) : ‖ρ (z (w i))‖ ≤ ‖z‖ := by
  refine (NonUnitalStarAlgHom.norm_apply_le ρ _).trans ?_
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact z.toBCF.norm_coe_le_norm (w i)

def spectralOp (z : C₀(ℝ,B)) : TensorCompletion H₁ H₂ →L[ℂ] TensorCompletion H₁ H₂ :=
  diagonalOp e (fun i => ρ (z (w i))) (norm_nonneg z) (norm_coefficient_le ρ w z)

omit [CompleteSpace H₁] in
theorem spectralOp_pure (z : C₀(ℝ,B)) (i : ι) (b : H₂) :
    spectralOp e ρ w z (pure (e i) b)=pure (e i) (ρ (z (w i)) b) :=
  diagonalOp_pure e _ _ _ i b

omit [CompleteSpace H₁] in
theorem norm_spectralOp_le (z : C₀(ℝ,B)) : ‖spectralOp e ρ w z‖ ≤ ‖z‖ :=
  norm_diagonalOp_le e _ _ _

omit [CompleteSpace H₁] in
theorem compact_spectralOp (hw : Tendsto (fun i => |w i|) cofinite atTop) (z : C₀(ℝ,B))
    (hρ : ∀ i,IsCompactOperator (ρ (z (w i)))) : IsCompactOperator (spectralOp e ρ w z) := by
  classical
  let V (i : ι) : TensorCompletion H₁ H₂ →L[ℂ] TensorCompletion H₁ H₂ :=
    (leg e i).toContinuousLinearMap.comp ((ρ (z (w i))).comp (leg (H₂:=H₂) e i).toContinuousLinearMap.adjoint)
  have hV (i : ι) : IsCompactOperator (V i) :=
    ((hρ i).clm_comp (leg e i).toContinuousLinearMap).comp_clm
      (leg (H₂:=H₂) e i).toContinuousLinearMap.adjoint
  have hsum (F : Finset ι) : IsCompactOperator (∑ i ∈ F,V i : TensorCompletion H₁ H₂ →L[ℂ] _) := by
    change (∑ i ∈ F,V i) ∈ compactOperator (RingHom.id ℂ) (TensorCompletion H₁ H₂)
      (TensorCompletion H₁ H₂)
    exact Submodule.sum_mem _ fun i _ => hV i
  have hadj (i j : ι) (b : H₂) : (leg (H₂:=H₂) e i).toContinuousLinearMap.adjoint (pure (e j) b)=
      if i=j then b else 0 := by
    refine ext_inner_left ℂ fun c => ?_
    rw [adjoint_inner_right]
    change ⟪pure (e i) c,pure (e j) b⟫_ℂ=_
    rw [inner_pure]
    split_ifs with h
    · subst h
      rw [inner_self_eq_norm_sq_to_K,e.orthonormal.1 i,RCLike.ofReal_one,one_pow,one_mul]
    · rw [e.orthonormal.2 h,zero_mul,inner_zero_right]
  have happ (F : Finset ι) (j : ι) (b : H₂) : (∑ i ∈ F,V i) (pure (e j) b)=
      if j ∈ F then pure (e j) (ρ (z (w j)) b) else 0 := by
    have h (i : ι) : V i (pure (e j) b)=if i=j then pure (e j) (ρ (z (w j)) b) else 0 := by
      change leg e i (ρ (z (w i)) ((leg (H₂:=H₂) e i).toContinuousLinearMap.adjoint (pure (e j) b)))=_
      rw [hadj]
      split_ifs with h
      · subst h
        rfl
      · rw [map_zero,map_zero]
    rw [_root_.sum_apply]
    simp only [h]
    rw [Finset.sum_ite_eq']
  have hclose : ∀ ε>0,∃ F : Finset ι,‖spectralOp e ρ w z-∑ i ∈ F,V i‖ ≤ ε := by
    intro ε hε
    have h₁ : ∀ᶠ x in cocompact ℝ,‖z x‖<ε := by
      have h := (ZeroAtInftyContinuousMapClass.zero_at_infty z).norm
      rw [norm_zero] at h
      exact h.eventually (gt_mem_nhds hε)
    obtain ⟨R,hR'⟩ : ∃ r : ℝ,∀ x : ℝ,r < |x| → ‖z x‖<ε := by
      obtain ⟨t,ht,hsub⟩ := mem_cocompact.mp h₁
      obtain ⟨r,hr⟩ := ht.isBounded.subset_closedBall 0
      refine ⟨r,fun x hx => hsub fun hxt => ?_⟩
      have := hr hxt
      rw [mem_closedBall_zero_iff,Real.norm_eq_abs] at this
      exact absurd this (not_le.mpr hx)
    have h₂ : {i | ¬R < |w i|}.Finite := eventually_cofinite.mp (hw.eventually (eventually_gt_atTop R))
    refine ⟨h₂.toFinset,?_⟩
    have hT (i : ι) : ‖if i ∈ h₂.toFinset then (0 : H₂ →L[ℂ] H₂) else ρ (z (w i))‖ ≤ ε := by
      split_ifs with h
      · rw [norm_zero]
        exact hε.le
      · rw [Finite.mem_toFinset,mem_ofPred_eq,not_not] at h
        exact (NonUnitalStarAlgHom.norm_apply_le ρ _).trans (hR' _ h).le
    have he : spectralOp e ρ w z-∑ i ∈ h₂.toFinset,V i=diagonalOp e _ hε.le hT := by
      refine ext_leg e fun j b => ?_
      rw [_root_.sub_apply,spectralOp_pure,happ,diagonalOp_pure]
      split_ifs with h
      · rw [sub_self,_root_.zero_apply,pure_zero_right]
      · rw [sub_zero]
    rw [he]
    exact norm_diagonalOp_le e _ _ _
  refine isClosed_setOfPred_isCompactOperator.closure_subset (Metric.mem_closure_iff.mpr
    fun ε hε => ?_)
  obtain ⟨F,hF⟩ := hclose (ε/2) (half_pos hε)
  refine ⟨_,hsum F,?_⟩
  rw [dist_eq_norm]
  exact hF.trans_lt (half_lt_self hε)

omit [CompleteSpace H₁] in
theorem compact_tensorOp_of_eigen (hw : Tendsto (fun i => |w i|) cofinite atTop) (g : C₀(ℝ,ℂ)) (b : B)
    (hb : IsCompactOperator (ρ b)) (S : H₁ →L[ℂ] H₁) (hS : ∀ i,S (e i)=g (w i) • e i) :
    IsCompactOperator (tensorOp S (ρ b)) := by
  have h : spectralOp e ρ w (Bost.Analytic.scalarCoefficientSection g b)=tensorOp S (ρ b) :=
    ext_leg e fun i c => by
      rw [spectralOp_pure,tensorOp_pure,hS,Bost.Analytic.scalarCoefficientSection_apply,map_smul,
        _root_.smul_apply,pure_smul_right,pure_smul_left]
  rw [← h]
  refine compact_spectralOp e ρ w hw _ fun i => ?_
  rw [Bost.Analytic.scalarCoefficientSection_apply,map_smul]
  exact hb.smul (g (w i))

def spectralHom : C₀(ℝ,B) →⋆ₙₐ[ℂ] (TensorCompletion H₁ H₂ →L[ℂ] TensorCompletion H₁ H₂) where
  toFun := spectralOp e ρ w
  map_smul' c z := ext_leg e fun i b => by
    rw [MonoidHom.id_apply,_root_.smul_apply,spectralOp_pure,spectralOp_pure,
      ZeroAtInftyContinuousMap.smul_apply,map_smul,_root_.smul_apply,
      pure_smul_right]
  map_zero' := ext_leg e fun i b => by
    rw [spectralOp_pure,ZeroAtInftyContinuousMap.zero_apply,map_zero,_root_.zero_apply,
      _root_.zero_apply,pure_zero_right]
  map_add' x y := ext_leg e fun i b => by
    rw [_root_.add_apply,spectralOp_pure,spectralOp_pure,spectralOp_pure,
      ZeroAtInftyContinuousMap.add_apply,map_add,_root_.add_apply,pure_add_right]
  map_mul' x y := ext_leg e fun i b => by
    rw [mul_apply_eq_comp,spectralOp_pure,spectralOp_pure,spectralOp_pure,
      ZeroAtInftyContinuousMap.mul_apply,map_mul,mul_apply_eq_comp]
  map_star' z := by
    change spectralOp e ρ w (star z)=adjoint (spectralOp e ρ w z)
    refine (eq_adjoint_iff _ _).mpr fun x y => ?_
    have h (i : ι) (b : H₂) (y : TensorCompletion H₁ H₂) :
        ⟪spectralOp e ρ w (star z) (pure (e i) b),y⟫_ℂ=⟪pure (e i) b,spectralOp e ρ w z y⟫_ℂ := by
      have h₁ : (innerSL ℂ (spectralOp e ρ w (star z) (pure (e i) b)))=
          (innerSL ℂ (pure (e i) b)).comp (spectralOp e ρ w z) := by
        refine ext_leg e fun j c => ?_
        rw [innerSL_apply_apply,comp_apply,innerSL_apply_apply,spectralOp_pure,spectralOp_pure,
          inner_pure,inner_pure,ZeroAtInftyContinuousMap.star_apply,map_star]
        by_cases hij : i=j
        · subst hij
          rw [star_eq_adjoint,adjoint_inner_left]
        · rw [e.orthonormal.2 hij,zero_mul,zero_mul]
      exact congrArg (fun f : TensorCompletion H₁ H₂ →L[ℂ] ℂ => f y) h₁
    have h₂ : (innerSL ℂ y).comp (spectralOp e ρ w (star z))=
        innerSL ℂ (spectralOp e ρ w z y) := by
      refine ext_leg e fun i b => ?_
      rw [comp_apply,innerSL_apply_apply,innerSL_apply_apply,← inner_conj_symm,h,inner_conj_symm]
    have h₃ := congrArg (fun f : TensorCompletion H₁ H₂ →L[ℂ] ℂ => f x) h₂
    rw [comp_apply,innerSL_apply_apply,innerSL_apply_apply] at h₃
    rw [← inner_conj_symm,h₃,inner_conj_symm]

omit [CompleteSpace H₁] in
theorem spectralHom_apply (z : C₀(ℝ,B)) : spectralHom e ρ w z=spectralOp e ρ w z := rfl

omit [CompleteSpace H₁] in
theorem spectralHom_tensor (g : C₀(ℝ,ℂ)) (b : B) (S : H₁ →L[ℂ] H₁)
    (hS : ∀ i,S (e i)=g (w i) • e i) :
    spectralHom e ρ w (Bost.Analytic.scalarCoefficientSection g b)=tensorOp S (ρ b) :=
  ext_leg e fun i c => by
    rw [spectralHom_apply,spectralOp_pure,tensorOp_pure,hS,
      Bost.Analytic.scalarCoefficientSection_apply,map_smul,_root_.smul_apply,
      pure_smul_right,pure_smul_left]

end

section

variable [CompleteSpace H₁] [CompleteSpace H₂] {B : Type*} [NonUnitalCStarAlgebra B]
  (ρ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (φ : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] C₀(ℝ,H₁ →L[ℂ] H₁))
  {ι : ℝ → Type*} (e : ∀ x,HilbertBasis (ι x) ℂ H₁) (w : ∀ x,ι x → ℝ)
  (h : ∀ x g i,φ g x (e x i)=g (w x i) • e x i)

include h

theorem spectralField_continuous (z : C₀(ℝ,B)) :
    Continuous (fun x => spectralHom (e x) ρ (w x) z) ∧
      Tendsto (fun x => spectralHom (e x) ρ (w x) z) (cocompact ℝ) (𝓝 0) := by
  let P (z : C₀(ℝ,B)) : Prop := Continuous (fun x => spectralHom (e x) ρ (w x) z) ∧
    Tendsto (fun x => spectralHom (e x) ρ (w x) z) (cocompact ℝ) (𝓝 0)
  change P z
  have hb (x : ℝ) (z z' : C₀(ℝ,B)) :
      dist (spectralHom (e x) ρ (w x) z) (spectralHom (e x) ρ (w x) z') ≤ dist z z' := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact norm_spectralOp_le (e x) ρ (w x) (z-z')
  have hc : IsClosed {z : C₀(ℝ,B) | P z} := by
    refine isClosed_of_closure_subset fun z hz => ?_
    have hu : TendstoUniformly (fun z' x => spectralHom (e x) ρ (w x) z')
        (fun x => spectralHom (e x) ρ (w x) z) (𝓝[{z : C₀(ℝ,B) | P z}] z) := by
      refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z hε)] with z' hz' x
      exact (hb x z z').trans_lt (by rwa [dist_comm])
    have : (𝓝[{z : C₀(ℝ,B) | P z}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
    have hP : ∀ᶠ z' in 𝓝[{z : C₀(ℝ,B) | P z}] z,P z' := eventually_mem_nhdsWithin
    refine ⟨hu.continuous (hP.mono fun _ h => h.1).frequently,?_⟩
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨z',hz',hP'⟩ :=
      ((Metric.tendstoUniformly_iff.mp hu (ε/2) (half_pos hε)).and hP).exists
    filter_upwards [Metric.tendsto_nhds.mp hP'.2 (ε/2) (half_pos hε)] with x hx
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hz' x) hx).trans_eq (add_halves ε))
  have hsum (a b : C₀(ℝ,B)) (ha : P a) (hb' : P b) : P (a+b) := by
    refine ⟨?_,?_⟩
    · simp only [map_add]
      exact ha.1.add hb'.1
    · simp only [map_add]
      simpa only [add_zero] using ha.2.add hb'.2
  have h0 : P 0 := by
    refine ⟨?_,?_⟩
    · simp only [map_zero]
      exact continuous_const
    · simp only [map_zero]
      exact tendsto_const_nhds
  have ht (g : C₀(ℝ,ℂ)) (b : B) : P (Bost.Analytic.scalarCoefficientSection g b) := by
    have he (x : ℝ) : spectralHom (e x) ρ (w x) (Bost.Analytic.scalarCoefficientSection g b)=
        tensorOp (φ g x) (ρ b) :=
      spectralHom_tensor (e x) ρ (w x) g b _ (h x g)
    have hd (x y : ℝ) : ‖tensorOp (φ g x) (ρ b)-tensorOp (φ g y) (ρ b)‖ ≤
        ‖φ g x-φ g y‖*‖ρ b‖ := by
      rw [← tensorOp_sub_left]
      exact norm_tensorOp_le _ _
    refine ⟨?_,?_⟩
    · simp only [he]
      refine continuous_iff_continuousAt.mpr fun y => ?_
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun x => hd x y) ?_)
      have h₁ := (tendsto_iff_norm_sub_tendsto_zero.mp ((map_continuous (φ g)).tendsto y)).mul_const
        ‖ρ b‖
      rwa [zero_mul] at h₁
    · simp only [he]
      refine squeeze_zero_norm (a:=fun x => ‖φ g x‖*‖ρ b‖) (fun x => norm_tensorOp_le _ _) ?_
      have h₁ := (ZeroAtInftyContinuousMapClass.zero_at_infty (φ g)).norm.mul_const ‖ρ b‖
      rwa [norm_zero,zero_mul] at h₁
  have hd := Bost.Analytic.denseRange_c0CoefficientTensor (𝕜:=ℂ) (X:=ℝ) (V:=B)
  have hr : range (Bost.Analytic.c0CoefficientTensor (𝕜:=ℂ) (X:=ℝ) (V:=B)) ⊆
      {z : C₀(ℝ,B) | P z} := by
    rintro _ ⟨u,rfl⟩
    change P (Bost.Analytic.c0CoefficientTensor u)
    induction u using TensorProduct.inductionOn with
    | tmul g b =>
      rw [Bost.Analytic.c0CoefficientTensor_tmul]
      exact ht g b
    | add x y hx hy =>
      rw [map_add]
      exact hsum _ _ hx hy
  exact hc.closure_subset_iff.mpr hr (hd z)

def spectralField : C₀(ℝ,B) →⋆ₙₐ[ℂ]
    C₀(ℝ,TensorCompletion H₁ H₂ →L[ℂ] TensorCompletion H₁ H₂) where
  toFun z := ⟨⟨fun x => spectralHom (e x) ρ (w x) z,(spectralField_continuous ρ φ e w h z).1⟩,
    (spectralField_continuous ρ φ e w h z).2⟩
  map_smul' c z := ZeroAtInftyContinuousMap.ext fun x => map_smul (spectralHom (e x) ρ (w x)) c z
  map_zero' := ZeroAtInftyContinuousMap.ext fun x => map_zero (spectralHom (e x) ρ (w x))
  map_add' a b := ZeroAtInftyContinuousMap.ext fun x => map_add (spectralHom (e x) ρ (w x)) a b
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun x => map_mul (spectralHom (e x) ρ (w x)) a b
  map_star' a := ZeroAtInftyContinuousMap.ext fun x => map_star (spectralHom (e x) ρ (w x)) a

theorem spectralField_apply (z : C₀(ℝ,B)) (x : ℝ) :
    spectralField ρ φ e w h z x=spectralHom (e x) ρ (w x) z := rfl

theorem spectralField_tensor (g : C₀(ℝ,ℂ)) (b : B) (x : ℝ) :
    spectralField ρ φ e w h (Bost.Analytic.scalarCoefficientSection g b) x=
      tensorOp (φ g x) (ρ b) :=
  spectralHom_tensor (e x) ρ (w x) g b _ (h x g)

theorem norm_spectralField_le (z : C₀(ℝ,B)) : ‖spectralField ρ φ e w h z‖ ≤ ‖z‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
    norm_spectralOp_le (e x) ρ (w x) z

end

end Bost.Amenable.HigsonKasparov.TensorHilbert
