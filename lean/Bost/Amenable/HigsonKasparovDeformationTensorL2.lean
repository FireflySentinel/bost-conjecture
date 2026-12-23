module

public import Bost.Amenable.HigsonKasparovDeformationSection
public import Bost.Amenable.HigsonKasparovTensorCompletion
public import Bost.KK.BottTensorMixed
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace TensorProduct

namespace Bost.Amenable.HigsonKasparov.TensorHilbert

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

theorem tensorOp_add_right (S : H₁ →L[ℂ] H₁) (T T' : H₂ →L[ℂ] H₂) :
    tensorOp S (T+T')=tensorOp S T+tensorOp S T' :=
  ext_pure fun a b => by
    rw [_root_.add_apply,tensorOp_pure,tensorOp_pure,tensorOp_pure,
      _root_.add_apply,pure_add_right]

theorem tensorOp_smul_left (c : ℂ) (S : H₁ →L[ℂ] H₁) (T : H₂ →L[ℂ] H₂) :
    tensorOp (c • S) T=c • tensorOp S T :=
  ext_pure fun a b => by
    rw [_root_.smul_apply,tensorOp_pure,tensorOp_pure,_root_.smul_apply,pure_smul_left]

theorem tensorOp_smul_right (c : ℂ) (S : H₁ →L[ℂ] H₁) (T : H₂ →L[ℂ] H₂) :
    tensorOp S (c • T)=c • tensorOp S T :=
  ext_pure fun a b => by
    rw [_root_.smul_apply,tensorOp_pure,tensorOp_pure,_root_.smul_apply,pure_smul_right]

theorem tensorOp_star [CompleteSpace H₁] [CompleteSpace H₂] (S : H₁ →L[ℂ] H₁)
    (T : H₂ →L[ℂ] H₂) : tensorOp (star S) (star T)=star (tensorOp S T) := by
  refine ext_pure fun a b => ?_
  refine ext_inner_left ℂ fun z => ?_
  rw [star_eq_adjoint (tensorOp S T),adjoint_inner_right]
  have h : (innerSL ℂ z).comp (tensorOp (star S) (star T)) =
      (innerSL ℂ (tensorOp S T z)).comp
        (ContinuousLinearMap.id ℂ (TensorCompletion H₁ H₂)) := by
    have h' : ∀ a b, ⟪z,tensorOp (star S) (star T) (pure a b)⟫_ℂ=
        ⟪tensorOp S T z,pure a b⟫_ℂ := by
      intro a b
      have hz : (innerSL ℂ (tensorOp (star S) (star T) (pure a b))) =
          (innerSL ℂ (pure a b)).comp (tensorOp S T) := by
        refine ext_pure fun c d => ?_
        change ⟪tensorOp (star S) (star T) (pure a b),pure c d⟫_ℂ=
          ⟪pure a b,tensorOp S T (pure c d)⟫_ℂ
        rw [tensorOp_pure,tensorOp_pure,inner_pure,inner_pure,star_eq_adjoint,star_eq_adjoint,
          adjoint_inner_left,adjoint_inner_left]
      have h := congrArg (fun L : TensorCompletion H₁ H₂ →L[ℂ] ℂ => L z) hz
      change ⟪tensorOp (star S) (star T) (pure a b),z⟫_ℂ=⟪pure a b,tensorOp S T z⟫_ℂ at h
      rw [← inner_conj_symm,h,inner_conj_symm]
    exact ext_pure h'
  exact congrArg (fun L : TensorCompletion H₁ H₂ →L[ℂ] ℂ => L (pure a b)) h

theorem isCompactOperator_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : IsCompactOperator (InnerProductSpace.rankOne ℂ x y) := by
  have h : IsCompactOperator (innerSL ℂ y) := by
    refine ⟨Metric.closedBall 0 ‖y‖,isCompact_closedBall _ _,?_⟩
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun z hz => ?_
    rw [mem_ball_zero_iff] at hz
    rw [mem_preimage,mem_closedBall_zero_iff,innerSL_apply_apply]
    exact (norm_inner_le_norm y z).trans (mul_le_of_le_one_right (norm_nonneg _) hz.le)
  have he : InnerProductSpace.rankOne ℂ x y =
      (ContinuousLinearMap.toSpanSingleton ℂ x).comp (innerSL ℂ y) :=
    ContinuousLinearMap.ext fun z => rfl
  rw [he]
  exact h.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ x)

theorem tensorOp_rankOne (x y : H₁) (u v : H₂) :
    tensorOp (InnerProductSpace.rankOne ℂ x y) (InnerProductSpace.rankOne ℂ u v)=
      InnerProductSpace.rankOne ℂ (pure x u) (pure y v) := by
  refine ext_pure fun a b => ?_
  rw [tensorOp_pure,InnerProductSpace.rankOne_apply,InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply,inner_pure,pure_smul_left,pure_smul_right,smul_smul]

theorem isCompactOperator_tensorOp [CompleteSpace H₁] [CompleteSpace H₂] {S : H₁ →L[ℂ] H₁}
    {T : H₂ →L[ℂ] H₂} (hS : IsCompactOperator S) (hT : IsCompactOperator T) :
    IsCompactOperator (tensorOp S T) := by
  let C : Submodule ℂ (TensorCompletion H₁ H₂ →L[ℂ] TensorCompletion H₁ H₂) :=
    compactOperator (RingHom.id ℂ) (TensorCompletion H₁ H₂) (TensorCompletion H₁ H₂)
  have hC : IsClosed (C : Set (TensorCompletion H₁ H₂ →L[ℂ] TensorCompletion H₁ H₂)) :=
    isClosed_setOfPred_isCompactOperator (σ₁₂:=RingHom.id ℂ) (M₁:=TensorCompletion H₁ H₂)
      (M₂:=TensorCompletion H₁ H₂)
  have h₁ (x y : H₁) : IsCompactOperator (tensorOp (InnerProductSpace.rankOne ℂ x y) T) := by
    let R : (H₂ →L[ℂ] H₂) →L[ℂ] (TensorCompletion H₁ H₂ →L[ℂ] TensorCompletion H₁ H₂) :=
      LinearMap.mkContinuous
        { toFun := fun T => tensorOp (InnerProductSpace.rankOne ℂ x y) T
          map_add' := tensorOp_add_right _
          map_smul' := fun c T => tensorOp_smul_right c _ T }
        ‖InnerProductSpace.rankOne ℂ x y‖ (fun T => norm_tensorOp_le _ T)
    have hs : Submodule.span ℂ (range fun p : H₂ × H₂ => InnerProductSpace.rankOne ℂ p.1 p.2) ≤
        C.comap R.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨u,v⟩,rfl⟩
      change IsCompactOperator (tensorOp (InnerProductSpace.rankOne ℂ x y)
        (InnerProductSpace.rankOne ℂ u v))
      rw [tensorOp_rankOne]
      exact isCompactOperator_rankOne _ _
    exact Submodule.topologicalClosure_minimal _ hs (hC.preimage R.continuous)
      (Bost.KK.BottTensor.compactOperator_mem_mixed_scalar H₂ H₂ T hT)
  let L : (H₁ →L[ℂ] H₁) →L[ℂ] (TensorCompletion H₁ H₂ →L[ℂ] TensorCompletion H₁ H₂) :=
    LinearMap.mkContinuous
      { toFun := fun S => tensorOp S T
        map_add' := fun S S' => tensorOp_add_left S S' T
        map_smul' := fun c S => tensorOp_smul_left c S T }
      ‖T‖ (fun S => (norm_tensorOp_le S T).trans_eq (mul_comm _ _))
  have hs : Submodule.span ℂ (range fun p : H₁ × H₁ => InnerProductSpace.rankOne ℂ p.1 p.2) ≤
      C.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact h₁ x y
  exact Submodule.topologicalClosure_minimal _ hs (hC.preimage L.continuous)
    (Bost.KK.BottTensor.compactOperator_mem_mixed_scalar H₁ H₁ S hS)

end Bost.Amenable.HigsonKasparov.TensorHilbert

namespace Bost.Amenable.HigsonKasparov.Deformation

open TensorHilbert (TensorCompletion)

section Product

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem memLp_prodFunction (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    MemLp (fun p : X × Y => f p.1*g p.2) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : X × Y => f p.1*g p.2) (μ.prod ν) :=
    (Lp.aestronglyMeasurable f).comp_fst.mul (Lp.aestronglyMeasurable g).comp_snd
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)).mul_prod
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g))).congr
    (.of_forall fun p => ?_)
  change ‖f p.1‖^2*‖g p.2‖^2=‖f p.1*g p.2‖^2
  rw [norm_mul,mul_pow]

def prodLp (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) := (memLp_prodFunction f g).toLp _

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem prodLp_ae (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ⇑(prodLp f g) =ᵐ[μ.prod ν] fun p => f p.1*g p.2 := MemLp.coeFn_toLp _

theorem inner_prodLp (f f' : Lp ℂ 2 μ) (g g' : Lp ℂ 2 ν) :
    ⟪prodLp f g,prodLp f' g'⟫_ℂ=⟪f,f'⟫_ℂ*⟪g,g'⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [prodLp_ae f g,prodLp_ae f' g'] with p h h'
  rw [h,h',RCLike.inner_apply,RCLike.inner_apply,RCLike.inner_apply,map_mul]
  ring

def prodLinear : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mk₂ ℂ prodLp
    (fun f f' g => by
      apply Lp.ext
      filter_upwards [prodLp_ae (f+f') g,prodLp_ae f g,prodLp_ae f' g,
        Lp.coeFn_add (prodLp f g) (prodLp f' g),
        (Measure.quasiMeasurePreserving_fst (ν:=ν)).ae (Lp.coeFn_add f f')] with p h h₁ h₂ h₃ h₄
      rw [h,h₃,h₄,Pi.add_apply,Pi.add_apply,h₁,h₂,add_mul])
    (fun c f g => by
      apply Lp.ext
      filter_upwards [prodLp_ae (c • f) g,prodLp_ae f g,Lp.coeFn_smul c (prodLp f g),
        (Measure.quasiMeasurePreserving_fst (ν:=ν)).ae (Lp.coeFn_smul c f)] with p h h₁ h₂ h₃
      rw [h,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₁,smul_mul_assoc])
    (fun f g g' => by
      apply Lp.ext
      filter_upwards [prodLp_ae f (g+g'),prodLp_ae f g,prodLp_ae f g',
        Lp.coeFn_add (prodLp f g) (prodLp f g'),
        (Measure.quasiMeasurePreserving_snd (μ:=μ)).ae (Lp.coeFn_add g g')] with p h h₁ h₂ h₃ h₄
      rw [h,h₃,h₄,Pi.add_apply,Pi.add_apply,h₁,h₂,mul_add])
    (fun c f g => by
      apply Lp.ext
      filter_upwards [prodLp_ae f (c • g),prodLp_ae f g,Lp.coeFn_smul c (prodLp f g),
        (Measure.quasiMeasurePreserving_snd (μ:=μ)).ae (Lp.coeFn_smul c g)] with p h h₁ h₂ h₃
      rw [h,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₁,mul_smul_comm])

theorem inner_prodTensor (z w : Lp ℂ 2 μ ⊗[ℂ] Lp ℂ 2 ν) :
    ⟪TensorProduct.lift prodLinear z,TensorProduct.lift prodLinear w⟫_ℂ=⟪z,w⟫_ℂ := by
  induction z using TensorProduct.inductionOn with
  | tmul f g =>
    induction w using TensorProduct.inductionOn with
    | tmul f' g' => exact (inner_prodLp f f' g g').trans (TensorProduct.inner_tmul ℂ f f' g g').symm
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add,inner_add_right,hw₁,hw₂]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add,inner_add_left,hz₁,hz₂]

def prodEmbedding : Lp ℂ 2 μ ⊗[ℂ] Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν) :=
  (TensorProduct.lift prodLinear).isometryOfInner inner_prodTensor

def prodIsometry : TensorCompletion (Lp ℂ 2 μ) (Lp ℂ 2 ν) →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν) where
  toLinearMap := (TensorHilbert.liftDense prodEmbedding.toContinuousLinearMap).toLinearMap
  norm_map' z := by
    refine TensorHilbert.denseRange_embed.induction_on z
      (isClosed_eq (TensorHilbert.liftDense prodEmbedding.toContinuousLinearMap).continuous.norm
        continuous_norm) fun x => ?_
    change ‖TensorHilbert.liftDense prodEmbedding.toContinuousLinearMap (TensorHilbert.embed x)‖=_
    rw [TensorHilbert.liftDense_embed,TensorHilbert.embed.norm_map]
    exact prodEmbedding.norm_map x

theorem prodIsometry_pure (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    prodIsometry (TensorHilbert.pure f g)=prodLp f g := by
  change TensorHilbert.liftDense prodEmbedding.toContinuousLinearMap
    (TensorHilbert.embed (f ⊗ₜ[ℂ] g))=_
  rw [TensorHilbert.liftDense_embed]
  rfl

omit [SigmaFinite μ] in
theorem setIntegral_prod_eq_zero_of_inner_prodLp (h : Lp ℂ 2 (μ.prod ν))
    (hh : ∀ f g, ⟪prodLp (μ:=μ) (ν:=ν) f g,h⟫_ℂ=0) (A : Set X) (C : Set Y)
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hμ : μ A≠∞) (hν : ν C≠∞) :
    ∫ p in A ×ˢ C, h p ∂μ.prod ν=0 := by
  have hm : (μ.prod ν) (A ×ˢ C)≠∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hμ hν
  have he : prodLp (indicatorConstLp 2 hA hμ (1:ℂ)) (indicatorConstLp 2 hC hν (1:ℂ)) =
      indicatorConstLp 2 (hA.prod hC) hm (1:ℂ) := by
    apply Lp.ext
    filter_upwards [prodLp_ae (indicatorConstLp 2 hA hμ (1:ℂ)) (indicatorConstLp 2 hC hν (1:ℂ)),
      (Measure.quasiMeasurePreserving_fst (ν:=ν)).ae
        (indicatorConstLp_coeFn (p:=2) (hs:=hA) (hμs:=hμ) (c:=(1:ℂ))),
      (Measure.quasiMeasurePreserving_snd (μ:=μ)).ae
        (indicatorConstLp_coeFn (p:=2) (hs:=hC) (hμs:=hν) (c:=(1:ℂ))),
      indicatorConstLp_coeFn (p:=2) (hs:=hA.prod hC) (hμs:=hm) (c:=(1:ℂ))] with p h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄]
    by_cases ha : p.1∈A <;> by_cases hc : p.2∈C <;> simp [ha,hc,Set.mem_prod]
  have := hh (indicatorConstLp 2 hA hμ (1:ℂ)) (indicatorConstLp 2 hC hν (1:ℂ))
  rwa [he,L2.inner_indicatorConstLp_one] at this

theorem eq_zero_of_inner_prodLp (h : Lp ℂ 2 (μ.prod ν))
    (hh : ∀ f g, ⟪prodLp (μ:=μ) (ν:=ν) f g,h⟫_ℂ=0) : h=0 := by
  have hint : ∀ s : Set (X × Y), (μ.prod ν) s<∞ → IntegrableOn h s (μ.prod ν) := by
    intro s hs
    have : IsFiniteMeasure ((μ.prod ν).restrict s) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ((Lp.memLp h).restrict s).integrable one_le_two
  let B : ℕ → Set (X × Y) := fun n => spanningSets μ n ×ˢ spanningSets ν n
  have hBm (n : ℕ) : MeasurableSet (B n) :=
    (measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n)
  have hBf (n : ℕ) : (μ.prod ν) (B n)<∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_spanningSets_lt_top μ n) (measure_spanningSets_lt_top ν n)
  have hbox (n : ℕ) : ∀ t : Set (X × Y), MeasurableSet t → ∫ p in B n ∩ t, h p ∂μ.prod ν=0 := by
    have hBz : ∫ p in B n, h p ∂μ.prod ν=0 :=
      setIntegral_prod_eq_zero_of_inner_prodLp h hh _ _ (measurableSet_spanningSets μ n)
        (measurableSet_spanningSets ν n) (measure_spanningSets_lt_top μ n).ne
        (measure_spanningSets_lt_top ν n).ne
    refine MeasurableSpace.induction_on_inter
      (C:=fun t _ => ∫ p in B n ∩ t, h p ∂μ.prod ν=0) generateFrom_prod.symm isPiSystem_prod
      ?_ ?_ ?_ ?_
    · rw [inter_empty,setIntegral_empty]
    · rintro t ⟨A,hA,C,hC,rfl⟩
      change ∫ p in (spanningSets μ n ×ˢ spanningSets ν n) ∩ (A ×ˢ C), h p ∂μ.prod ν=0
      rw [prod_inter_prod]
      exact setIntegral_prod_eq_zero_of_inner_prodLp h hh _ _
        ((measurableSet_spanningSets μ n).inter hA) ((measurableSet_spanningSets ν n).inter hC)
        (measure_ne_top_of_subset inter_subset_left (measure_spanningSets_lt_top μ n).ne)
        (measure_ne_top_of_subset inter_subset_left (measure_spanningSets_lt_top ν n).ne)
    · intro t ht h₀
      have h₁ := integral_inter_add_sdiff ht (hint (B n) (hBf n))
      rw [h₀,zero_add,hBz,sdiff_eq] at h₁
      exact h₁
    · intro f hd hfm hf
      rw [inter_iUnion,integral_iUnion (fun i => (hBm n).inter (hfm i))
        (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right)
        (hint _ ((measure_mono (iUnion_subset fun i => inter_subset_left)).trans_lt (hBf n)))]
      simp only [hf,tsum_zero]
  have hz : ∀ s : Set (X × Y), MeasurableSet s → (μ.prod ν) s<∞ → ∫ p in s, h p ∂μ.prod ν=0 := by
    intro s hs hsf
    have hu : (⋃ n, B n ∩ s)=s := by
      rw [← iUnion_inter,show (⋃ n, B n)=univ from ?_,univ_inter]
      change (⋃ n, spanningSets μ n ×ˢ spanningSets ν n)=univ
      rw [iUnion_prod_of_monotone (monotone_spanningSets μ) (monotone_spanningSets ν),
        iUnion_spanningSets,iUnion_spanningSets,univ_prod_univ]
    have ht := tendsto_setIntegral_of_monotone (μ:=μ.prod ν) (f:=fun p => h p)
      (s:=fun n => B n ∩ s) (fun n => (hBm n).inter hs)
      (fun n m hnm => inter_subset_inter_left _
        (prod_mono (monotone_spanningSets μ hnm) (monotone_spanningSets ν hnm)))
      (by rw [hu]; exact hint s hsf)
    rw [hu] at ht
    simp only [hbox _ s hs] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  exact (Lp.eq_zero_iff_ae_eq_zero).2
    (Lp.ae_eq_zero_of_forall_setIntegral_eq_zero h two_ne_zero ENNReal.ofNat_ne_top
      (fun s _ hs => hint s hs) hz)

theorem prodIsometry_surjective : Function.Surjective (prodIsometry (μ:=μ) (ν:=ν)) := by
  let S := (prodIsometry (μ:=μ) (ν:=ν)).toLinearMap.range
  have hS : IsClosed (S : Set (Lp ℂ 2 (μ.prod ν))) :=
    (prodIsometry (μ:=μ) (ν:=ν)).isometry.isUniformInducing.isComplete_range.isClosed
  have htop : S=⊤ := by
    have : CompleteSpace S := hS.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff,Submodule.eq_bot_iff]
    intro h hh
    refine eq_zero_of_inner_prodLp h fun f g => ?_
    exact hh (prodLp f g) ⟨TensorHilbert.pure f g,prodIsometry_pure f g⟩
  intro h
  have : h∈S := by
    rw [htop]
    trivial
  exact this

end Product

variable {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : E ≃ₗᵢ[ℝ] WithLp 2 (V × W))

theorem measurePreserving_splitting :
    MeasurePreserving (fun z => WithLp.ofLp (e z)) volume volume :=
  (WithLp.volume_preserving_ofLp V W).comp e.measurePreserving

theorem measurePreserving_unsplitting :
    MeasurePreserving (fun p : V × W => e.symm (WithLp.toLp 2 p)) volume volume :=
  e.symm.measurePreserving.comp (WithLp.volume_preserving_toLp V W)

def l2Unsplit : Lp ℂ 2 ((volume : Measure V).prod (volume : Measure W)) ≃ₗᵢ[ℂ] L2 E :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ (fun z => WithLp.ofLp (e z)) (measurePreserving_splitting e))
    fun x => by
      refine ⟨Lp.compMeasurePreserving (fun p : V × W => e.symm (WithLp.toLp 2 p))
        (measurePreserving_unsplitting e) x,?_⟩
      apply Lp.ext
      have h₁ := Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (fun p : V × W => e.symm (WithLp.toLp 2 p))
          (measurePreserving_unsplitting e) x) (measurePreserving_splitting e)
      have h₂ := (measurePreserving_splitting e).quasiMeasurePreserving.ae
        (Lp.coeFn_compMeasurePreserving x (measurePreserving_unsplitting e))
      filter_upwards [h₁,h₂] with z hz hz'
      refine hz.trans (hz'.trans (congrArg x ?_))
      exact e.symm_apply_apply z

def l2Tensor : TensorCompletion (L2 V) (L2 W) ≃ₗᵢ[ℂ] L2 E :=
  (LinearIsometryEquiv.ofSurjective (prodIsometry (μ:=(volume : Measure V))
    (ν:=(volume : Measure W))) prodIsometry_surjective).trans (l2Unsplit e)

theorem l2Tensor_pure_ae (f : L2 V) (g : L2 W) :
    ⇑(l2Tensor e (TensorHilbert.pure f g)) =ᵐ[volume] fun z => f (e z).fst*g (e z).snd := by
  have he : l2Tensor e (TensorHilbert.pure f g)=
      Lp.compMeasurePreserving (fun z => WithLp.ofLp (e z)) (measurePreserving_splitting e)
        (prodLp f g) :=
    congrArg (l2Unsplit e) (prodIsometry_pure f g)
  rw [he]
  filter_upwards [Lp.coeFn_compMeasurePreserving (prodLp f g) (measurePreserving_splitting e),
    (measurePreserving_splitting e).quasiMeasurePreserving.ae (prodLp_ae f g)] with z hz hz'
  exact hz.trans hz'

def operatorTensor (S : Operators V) (T : Operators W) : Operators E :=
  (l2Tensor e).conjStarAlgEquiv (TensorHilbert.tensorOp S T)

theorem operatorTensor_pure (S : Operators V) (T : Operators W) (f : L2 V) (g : L2 W) :
    operatorTensor e S T (l2Tensor e (TensorHilbert.pure f g))=
      l2Tensor e (TensorHilbert.pure (S f) (T g)) := by
  change l2Tensor e (TensorHilbert.tensorOp S T
    ((l2Tensor e).symm (l2Tensor e (TensorHilbert.pure f g))))=_
  rw [LinearIsometryEquiv.symm_apply_apply,TensorHilbert.tensorOp_pure]

theorem operatorTensor_mul (S S' : Operators V) (T T' : Operators W) :
    operatorTensor e (S*S') (T*T')=operatorTensor e S T*operatorTensor e S' T' := by
  rw [operatorTensor,TensorHilbert.tensorOp_mul,map_mul]
  rfl

theorem operatorTensor_add_left (S S' : Operators V) (T : Operators W) :
    operatorTensor e (S+S') T=operatorTensor e S T+operatorTensor e S' T := by
  rw [operatorTensor,TensorHilbert.tensorOp_add_left,map_add]
  rfl

theorem operatorTensor_add_right (S : Operators V) (T T' : Operators W) :
    operatorTensor e S (T+T')=operatorTensor e S T+operatorTensor e S T' := by
  rw [operatorTensor,TensorHilbert.tensorOp_add_right,map_add]
  rfl

theorem operatorTensor_smul_left (c : ℂ) (S : Operators V) (T : Operators W) :
    operatorTensor e (c • S) T=c • operatorTensor e S T := by
  rw [operatorTensor,TensorHilbert.tensorOp_smul_left,map_smul]
  rfl

theorem operatorTensor_smul_right (c : ℂ) (S : Operators V) (T : Operators W) :
    operatorTensor e S (c • T)=c • operatorTensor e S T := by
  rw [operatorTensor,TensorHilbert.tensorOp_smul_right,map_smul]
  rfl

theorem operatorTensor_star (S : Operators V) (T : Operators W) :
    operatorTensor e (star S) (star T)=star (operatorTensor e S T) := by
  rw [operatorTensor,TensorHilbert.tensorOp_star,map_star]
  rfl

theorem norm_operatorTensor_le (S : Operators V) (T : Operators W) :
    ‖operatorTensor e S T‖≤‖S‖*‖T‖ :=
  ((StarAlgEquiv.isometry (l2Tensor e).conjStarAlgEquiv).norm_map_of_map_zero
    (map_zero _) _).trans_le (TensorHilbert.norm_tensorOp_le S T)

theorem isCompactOperator_operatorTensor {S : Operators V} {T : Operators W}
    (hS : IsCompactOperator S) (hT : IsCompactOperator T) :
    IsCompactOperator (operatorTensor e S T) := by
  let P := (l2Tensor e).toContinuousLinearEquiv.toContinuousLinearMap
  let Q := (l2Tensor e).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change IsCompactOperator (P.comp ((TensorHilbert.tensorOp S T).comp Q))
  exact ((TensorHilbert.isCompactOperator_tensorOp hS hT).comp_clm Q).clm_comp P

def operatorTensorCLM : Operators V →L[ℂ] Operators W →L[ℂ] Operators E :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (operatorTensor e) (operatorTensor_add_left e) (operatorTensor_smul_left e)
      (operatorTensor_add_right e) (operatorTensor_smul_right e)) 1 fun S T => by
        rw [one_mul]
        exact norm_operatorTensor_le e S T

end Bost.Amenable.HigsonKasparov.Deformation
