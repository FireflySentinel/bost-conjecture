module

public import Bost.Amenable.HigsonKasparovDualDiracPath
public import Bost.Amenable.HigsonKasparovDilatedCfc
public import Bost.Amenable.HigsonKasparovSqrtCalculus

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement
open Bost.KK.Factorization
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)
local notation "Λ" => hilbertLeft A hlinear hcocycle

local instance factDualDiracUnit1 : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) := ⟨hilbertAlgebra_isCStar⟩

local instance unitCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

omit [CompleteSpace H] in
theorem hilbertLeft_apply_val (b x : HilbertAlgebra H) : (Λ b).val x = b*x := rfl

omit [CompleteSpace H] in
theorem norm_hilbertLeft (b : HilbertAlgebra H) : ‖Λ b‖ = ‖b‖ := by
  refine le_antisymm (NonUnitalStarAlgHom.norm_apply_le (Λ) b) ?_
  have h := (Λ b).val.le_opNorm (star b)
  change ‖b*star b‖ ≤ ‖Λ b‖*‖star b‖ at h
  rw [CStarRing.norm_self_mul_star,norm_star] at h
  rcases eq_or_ne ‖b‖ 0 with h₀ | h₀
  · rw [h₀]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) h₀.symm)

omit [CompleteSpace H] in
theorem injective_hilbertLeft : Function.Injective (Λ) :=
  (AddMonoidHomClass.isometry_of_norm (Λ) (norm_hilbertLeft A hlinear hcocycle)).injective

def leftRange : Submodule ℂ (M).adjointable :=
  LinearMap.range
    ({ toFun := fun b => Λ b
       map_add' := map_add (Λ)
       map_smul' := map_smul (Λ) } : HilbertAlgebra H →ₗ[ℂ] (M).adjointable)

omit [CompleteSpace H] in
theorem mem_leftRange {T : (M).adjointable} :
    T ∈ leftRange A hlinear hcocycle ↔ T ∈ range (Λ) := Iff.rfl

omit [CompleteSpace H] in
theorem isClosed_leftRange : IsClosed (leftRange A hlinear hcocycle : Set (M).adjointable) :=
  (AddMonoidHomClass.isometry_of_norm (Λ)
    (norm_hilbertLeft A hlinear hcocycle)).isClosedEmbedding.isClosed_range

omit [CompleteSpace H] in
theorem mul_mem_leftRange (T S : (M).adjointable) (h : S ∈ leftRange A hlinear hcocycle) :
    T*S ∈ leftRange A hlinear hcocycle := by
  obtain ⟨b,rfl⟩ := h
  refine ⟨T.val b,Subtype.ext (ContinuousLinearMap.ext fun x => ?_)⟩
  change T.val b*x = T.val (b*x)
  exact (adjointable_map_mul T b x).symm

omit [CompleteSpace H] in
theorem mem_leftRange_mul (T S : (M).adjointable) (h : T ∈ leftRange A hlinear hcocycle) :
    T*S ∈ leftRange A hlinear hcocycle := by
  obtain ⟨b,hb⟩ := h
  have h₁ := mul_mem_leftRange A hlinear hcocycle (star S) (Λ (star b))
    ⟨star b,rfl⟩
  obtain ⟨c,hc⟩ := h₁
  refine ⟨star c,?_⟩
  change Λ (star c) = T*S
  change Λ c = star S*Λ (star b) at hc
  rw [map_star,hc,star_mul,star_star,map_star,star_star]
  exact congrArg (· * S) hb

omit [CompleteSpace H] in
theorem mem_leftRange_of_compact (T : (M).adjointable)
    (hT : T.val ∈ (M).compactOperators) : T ∈ leftRange A hlinear hcocycle := by
  let L : HilbertAlgebra H →L[ℂ] (HilbertAlgebra H →L[ℂ] HilbertAlgebra H) :=
    ContinuousLinearMap.mul ℂ (HilbertAlgebra H)
  have hL : Isometry L := ContinuousLinearMap.isometry_mul ℂ (HilbertAlgebra H)
  have hc : IsClosed ((LinearMap.range L.toLinearMap :
      Submodule ℂ (HilbertAlgebra H →L[ℂ] HilbertAlgebra H)) :
        Set (HilbertAlgebra H →L[ℂ] HilbertAlgebra H)) := by
    rw [LinearMap.coe_range]
    exact hL.isClosedEmbedding.isClosed_range
  have h : (M).compactOperators ≤ LinearMap.range L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine ⟨x*star y,ContinuousLinearMap.ext fun z => ?_⟩
    change x*star y*z = x*(star y*z)
    rw [mul_assoc]
  obtain ⟨b,hb⟩ := h hT
  exact ⟨b,Subtype.ext hb⟩

def pullSymbol (f : C₀(openCube 1,ℂ)) : C₀(ℝ,ℂ) where
  toFun x := extendZero cubeCoordinate f ((((1-bottBoundedScalar x)/2 : ℝ)) : ℂ)
  continuous_toFun := (continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f).comp
    (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_bottBoundedScalar).div_const 2))
  zero_at_infty' := by
    have hf := continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f
    have h0 : extendZero cubeCoordinate f ((0:ℝ):ℂ) = 0 :=
      extend_eq_zero cubeCoordinate f zero_notMem_range_cubeCoordinate
    have h1 : extendZero cubeCoordinate f ((1:ℝ):ℂ) = 0 :=
      extend_eq_zero cubeCoordinate f one_notMem_range_cubeCoordinate
    have hb (l : Filter ℝ) (c : ℝ) (hc : c^2 = 1) (hl : Tendsto (fun x : ℝ => (1+x^2)⁻¹) l (𝓝 0))
        (hs : ∀ᶠ x in l, 0 ≤ c*x) : Tendsto bottBoundedScalar l (𝓝 c) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
        fun _ => norm_nonneg _) ?_ hl)
      filter_upwards [hs] with x hx
      refine le_trans ?_ (one_sub_abs_bottBoundedScalar_le x)
      have h₁ : bottBoundedScalar (c*x) = c*bottBoundedScalar x := by
        rw [bottBoundedScalar,bottBoundedScalar,mul_pow,hc,one_mul,mul_div_assoc]
      have h₂ : 0 ≤ c*bottBoundedScalar x := h₁ ▸ (bottBoundedScalar_nonneg_iff _).mpr hx
      have h₃ : |c| = 1 := by
        rw [← Real.sqrt_sq_eq_abs,hc,Real.sqrt_one]
      have h₄ : |bottBoundedScalar x| = c*bottBoundedScalar x := by
        rw [← abs_of_nonneg h₂,abs_mul,h₃,one_mul]
      have h₅ : ‖bottBoundedScalar x-c‖ = |c*bottBoundedScalar x-1| := by
        rw [Real.norm_eq_abs,show c*bottBoundedScalar x-1 = c*(bottBoundedScalar x-c) by
          rw [mul_sub,← pow_two,hc],abs_mul,h₃,one_mul]
      have h₆ := abs_bottBoundedScalar_le x
      rw [h₅,h₄,abs_sub_comm,abs_of_nonneg (by linarith [h₄ ▸ h₆])]
    have hi : Tendsto (fun x : ℝ => (1+x^2)⁻¹) (cocompact ℝ) (𝓝 0) := by
      have h₁ : Tendsto (fun x : ℝ => ‖x‖^2) (cocompact ℝ) atTop :=
        (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
      refine tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_left _ 1 h₁).congr fun x => ?_)
      rw [Real.norm_eq_abs,sq_abs]
    rw [cocompact_eq_atBot_atTop] at hi ⊢
    refine tendsto_sup.mpr ⟨?_,?_⟩
    · have h := hb atBot (-1) (by norm_num) (hi.mono_left le_sup_left) (by
        filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
        linarith)
      have h' : Tendsto (fun x => (((1-bottBoundedScalar x)/2 : ℝ) : ℂ)) atBot
          (𝓝 ((1:ℝ):ℂ)) := by
        refine (Complex.continuous_ofReal.tendsto _).comp ?_
        have h₂ := (h.const_sub 1).div_const 2
        rwa [show ((1:ℝ)-(-1))/2 = 1 by norm_num] at h₂
      have h'' := (hf.tendsto _).comp h'
      rwa [h1] at h''
    · have h := hb atTop 1 (by norm_num) (hi.mono_left le_sup_right) (by
        filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
        linarith)
      have h' : Tendsto (fun x => (((1-bottBoundedScalar x)/2 : ℝ) : ℂ)) atTop
          (𝓝 ((0:ℝ):ℂ)) := by
        refine (Complex.continuous_ofReal.tendsto _).comp ?_
        have h₂ := (h.const_sub 1).div_const 2
        rwa [show ((1:ℝ)-1)/2 = 0 by norm_num] at h₂
      have h'' := (hf.tendsto _).comp h'
      rwa [h0] at h''

def pullHom : C₀(openCube 1,ℂ) →⋆ₙₐ[ℂ] C₀(ℝ,ℂ) where
  toFun := pullSymbol
  map_smul' c f := ZeroAtInftyContinuousMap.ext fun _ =>
    congrFun (extendZero_smul cubeCoordinate isOpenEmbedding_cubeCoordinate c f) _
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ =>
    congrFun (extendZero_zero cubeCoordinate isOpenEmbedding_cubeCoordinate) _
  map_add' f f' := ZeroAtInftyContinuousMap.ext fun _ =>
    congrFun (extendZero_add cubeCoordinate isOpenEmbedding_cubeCoordinate f f') _
  map_mul' f f' := ZeroAtInftyContinuousMap.ext fun _ =>
    congrFun (extendZero_mul cubeCoordinate isOpenEmbedding_cubeCoordinate f f') _
  map_star' f := ZeroAtInftyContinuousMap.ext fun _ =>
    congrFun (extendZero_star cubeCoordinate isOpenEmbedding_cubeCoordinate f) _

omit [CompleteSpace H] in
theorem cfc_complement_dilatedProjection (θ : Ici (1:ℝ)) (f : C₀(openCube 1,ℂ)) :
    cfc (extendZero cubeCoordinate f) (1-dilatedProjection A hlinear hcocycle θ) =
      Λ (dualDiracMorphism H θ (pullSymbol f)) := by
  let F := dilatedBott A hlinear hcocycle θ
  have hF : IsStarNormal F := (dilatedBott_selfAdjoint A hlinear hcocycle θ).isStarNormal
  have hf := continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f
  let q : ℂ → ℂ := fun z => (1/2:ℂ)*(1-z)
  have hq : Continuous q := continuous_const.mul (continuous_const.sub continuous_id)
  have h₁ : cfc q F = 1-dilatedProjection A hlinear hcocycle θ := by
    change cfc (fun z => (1/2:ℂ)*(1-z)) F = 1-(1/2:ℂ) • (1+F)
    rw [cfc_const_mul (1/2:ℂ) (fun z => 1-z) F (continuous_const.sub continuous_id).continuousOn,
      cfc_sub (fun _ : ℂ => (1:ℂ)) (fun z => z) F continuousOn_const continuousOn_id,
      cfc_const_one ℂ F,cfc_id' ℂ F]
    module
  rw [← h₁,← cfc_comp' (extendZero cubeCoordinate f) q F hf.continuousOn hq.continuousOn]
  have h := cfc_dilatedBott A hlinear hcocycle θ (hf.comp hq) (dilation θ (pullSymbol f))
    (fun x => by
      change extendZero cubeCoordinate f
        ((((1-bottBoundedScalar ((θ:ℝ)⁻¹*x))/2 : ℝ)) : ℂ) = extendZero cubeCoordinate f (q _)
      congr 1
      change _ = (1/2:ℂ)*(1-((bottBoundedScalar ((θ:ℝ)⁻¹*x) : ℝ) : ℂ))
      push_cast
      ring)
  refine h.trans (congrArg (Λ) ?_)
  rw [dualDirac_unitTime_apply,dualDiracMorphism_apply]

omit [CompleteSpace H] in
theorem cfc_complement_mem (θ : Ici (1:ℝ)) (f : C₀(openCube 1,ℂ)) :
    cfc (extendZero cubeCoordinate f) (1-dilatedProjection A hlinear hcocycle θ) ∈
      leftRange A hlinear hcocycle :=
  ⟨_,(cfc_complement_dilatedProjection A hlinear hcocycle θ f).symm⟩

include A hlinear hcocycle in
omit [CompleteSpace H] in
theorem norm_bottProjection_le : ‖bottProjection (H:=H)‖ ≤ 2 := by
  have h : bottProjection (H:=H) = dilatedProjection A hlinear hcocycle unitTime := by
    have h₀ : bottDilationDefect unitTime = 0 := by
      ext x
      change ((bottBoundedScalar ((1:ℝ)⁻¹*x)-bottBoundedScalar x : ℝ) : ℂ) = 0
      rw [inv_one,one_mul,sub_self,Complex.ofReal_zero]
    have h₁ := dilatedProjection_sub A hlinear hcocycle unitTime
    rw [h₀,map_zero,map_zero,smul_zero,sub_eq_zero] at h₁
    exact h₁.symm
  rw [h]
  exact norm_dilatedProjection_le A hlinear hcocycle unitTime

def compressionRoot (V : Ici (1:ℝ) → (M).adjointable) (r : I) (t : Ici (1:ℝ)) : (M).adjointable :=
  cfc complementRoot (((r:ℝ) : ℂ) • V t)

omit [CompleteSpace H] [SeparableSpace H] in
theorem isSelfAdjoint_scaledUnit {V : Ici (1:ℝ) → (M).adjointable} (hV : ∀ t, IsSelfAdjoint (V t))
    (r : I) (t : Ici (1:ℝ)) :
    IsSelfAdjoint (((r:ℝ) : ℂ) • V t) :=
  IsSelfAdjoint.smul (show IsSelfAdjoint (((r:ℝ)) : ℂ) from Complex.conj_ofReal _) (hV t)

omit [CompleteSpace H] [SeparableSpace H] in
theorem norm_scaledUnit_le {V : Ici (1:ℝ) → (M).adjointable} (hVn : ∀ t, ‖V t‖ ≤ 1)
    (r : I) (t : Ici (1:ℝ)) : ‖((r:ℝ) : ℂ) • V t‖ ≤ 1 := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg r.property.1]
  exact (mul_le_mul r.property.2 (hVn t) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [CompleteSpace H] [SeparableSpace H] in
theorem norm_compressionRoot_le {V : Ici (1:ℝ) → (M).adjointable} (hV : ∀ t, IsSelfAdjoint (V t)) (hVn : ∀ t, ‖V t‖ ≤ 1)
    (r : I) (t : Ici (1:ℝ)) : ‖compressionRoot V r t‖ ≤ 2 :=
  norm_cfc_complementRoot_le (isSelfAdjoint_scaledUnit hV r t) (norm_scaledUnit_le hVn r t)

omit [CompleteSpace H] in
theorem one_sub_compressionRoot_mem {V : Ici (1:ℝ) → (M).adjointable} (hV : ∀ t, IsSelfAdjoint (V t)) (hVn : ∀ t, ‖V t‖ ≤ 1)
    (hVm : ∀ t, V t ∈ leftRange A hlinear hcocycle) (r : I)
    (t : Ici (1:ℝ)) : compressionRoot V r t-1 ∈ leftRange A hlinear hcocycle := by
  have h := cfc_sub_cfc_mem (leftRange A hlinear hcocycle) (isClosed_leftRange A hlinear hcocycle)
    (mul_mem_leftRange A hlinear hcocycle) (mem_leftRange_mul A hlinear hcocycle)
    (a:=((r:ℝ) : ℂ) • V t) (b:=0) (isSelfAdjoint_scaledUnit hV r t) (IsSelfAdjoint.zero _)
    (norm_scaledUnit_le hVn r t) (by rw [norm_zero]; exact zero_le_one)
    (by rw [sub_zero]; exact Submodule.smul_mem _ _ (hVm t)) continuous_complementRoot
  rwa [cfc_complementRoot_zero] at h

omit [CompleteSpace H] in
theorem cfc_compression_mem {V : Ici (1:ℝ) → (M).adjointable} (hV : ∀ t, IsSelfAdjoint (V t)) (hVn : ∀ t, ‖V t‖ ≤ 1)
    (hVm : ∀ t, V t ∈ leftRange A hlinear hcocycle)
    (θ : Ici (1:ℝ)) (r : I) (t : Ici (1:ℝ)) (f : C₀(openCube 1,ℂ)) :
    cfc (extendZero cubeCoordinate f) (1-compressionRoot V r t*
      dilatedProjection A hlinear hcocycle θ*compressionRoot V r t) ∈
        leftRange A hlinear hcocycle := by
  let S := compressionRoot V r t
  let Q := dilatedProjection A hlinear hcocycle θ
  have hS : IsSelfAdjoint S := isSelfAdjoint_cfc_complementRoot _
  have hQ : IsSelfAdjoint Q := dilatedProjection_selfAdjoint A hlinear hcocycle θ
  have hSn : ‖S‖ ≤ 2 := norm_compressionRoot_le hV hVn r t
  have hQn : ‖Q‖ ≤ 2 := norm_dilatedProjection_le A hlinear hcocycle θ
  have h₁ : S-1 ∈ leftRange A hlinear hcocycle :=
    one_sub_compressionRoot_mem A hlinear hcocycle hV hVn hVm r t
  have h₂ : (1-S*Q*S)-(1-Q) ∈ leftRange A hlinear hcocycle := by
    have he : (1-S*Q*S)-(1-Q) = -((S-1)*(Q*S)+Q*(S-1)) := by
      noncomm_ring
    rw [he]
    exact Submodule.neg_mem _ (Submodule.add_mem _ (mem_leftRange_mul A hlinear hcocycle _ _ h₁)
      (mul_mem_leftRange A hlinear hcocycle _ _ h₁))
  have h₃ : IsSelfAdjoint (1-S*Q*S) := by
    refine (IsSelfAdjoint.one _).sub ?_
    change star (S*Q*S) = _
    rw [star_mul,star_mul,hS.star_eq,hQ.star_eq,mul_assoc]
  have h₄ : ‖1-S*Q*S‖ ≤ 9 :=
    (norm_one_sub_compression_le hSn hQn).trans_eq (by norm_num)
  have h₅ : IsSelfAdjoint (1-Q) := (IsSelfAdjoint.one _).sub hQ
  have h₆ : ‖1-Q‖ ≤ 9 := by
    refine (norm_sub_le _ _).trans ?_
    have h : ‖(1 : (M).adjointable)‖ ≤ 1 := by
      change ‖ContinuousLinearMap.id ℂ (HilbertAlgebra H)‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    linarith
  have h := cfc_sub_cfc_mem (leftRange A hlinear hcocycle) (isClosed_leftRange A hlinear hcocycle)
    (mul_mem_leftRange A hlinear hcocycle) (mem_leftRange_mul A hlinear hcocycle)
    h₃ h₅ h₄ h₆ h₂
    (continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f)
  have h' := Submodule.add_mem _ h (cfc_complement_mem A hlinear hcocycle θ f)
  rwa [sub_add_cancel] at h'

end Bost.Amenable.HigsonKasparov
