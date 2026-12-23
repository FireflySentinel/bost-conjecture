module
public import Bost.Criterion.Universal.L2Module
public import Bost.Criterion.Universal.HilbertTensor
public import Bost.KK.Homomorphism
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace TensorProduct

namespace Bost.Criterion.Universal.L2GeneralTensor
open Analytic Statement KK.RealCStar KK L2Module

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] {S : Type*} [MeasurableSpace S] (M : HilbertModule 𝕜 B) (μ : Measure S)

local instance l2GeneralTensorRealB : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
local instance l2GeneralTensorScalarReal : NormedSpace ℝ 𝕜 := RCLike.toInnerProductSpaceReal.toNormedSpace
local instance l2GeneralTensorRealTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "H" => Lp 𝕜 2 μ
local notation "P" => HilbertTensor.pre M H
local notation "Q" => l2Pre M μ

def scalarRaw (a : M.V) : H →L[𝕜] Lp M.V 2 μ :=
  (((ContinuousLinearMap.id 𝕜 𝕜).smulRight a).compLpL 2 μ)

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem scalarRaw_ae (a : M.V) (v : H) : (scalarRaw M μ a v : S → M.V)=ᵐ[μ] fun t => v t • a :=
  ((ContinuousLinearMap.id 𝕜 𝕜).smulRight a).coeFn_compLpL v

def rawTensor : H →ₗ[𝕜] M.V →ₗ[𝕜] Lp M.V 2 μ where
  toFun v :=
    { toFun a := scalarRaw M μ a v
      map_add' a b := by
        apply Lp.ext
        filter_upwards [scalarRaw_ae M μ (a+b) v, scalarRaw_ae M μ a v, scalarRaw_ae M μ b v,
          Lp.coeFn_add (scalarRaw M μ a v) (scalarRaw M μ b v)] with t h₁ h₂ h₃ h₄
        rw [h₁,h₄,Pi.add_apply,h₂,h₃,smul_add]
      map_smul' r a := by
        apply Lp.ext
        filter_upwards [scalarRaw_ae M μ (r • a) v,scalarRaw_ae M μ a v,Lp.coeFn_smul r (scalarRaw M μ a v)] with t h₁ h₂ h₃
        rw [RingHom.id_apply,h₁,h₃,Pi.smul_apply,h₂,smul_comm] }
  map_add' v w := LinearMap.ext fun a => (scalarRaw M μ a).map_add v w
  map_smul' r v := LinearMap.ext fun a => (scalarRaw M μ a).map_smul r v

def rawTensorLin : H ⊗[𝕜] M.V →ₗ[𝕜] Lp M.V 2 μ := TensorProduct.lift (rawTensor M μ)

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
theorem rawTensorLin_tmul (v : H) (a : M.V) : rawTensorLin M μ (v ⊗ₜ a)=scalarRaw M μ a v := rfl

theorem rawTensorLin_pair_tmul (v w : H) (a b : M.V) :
    (Q).pair (rawTensorLin M μ (v ⊗ₜ a)) (rawTensorLin M μ (w ⊗ₜ b)) =
      (P).pair (v ⊗ₜ a) (w ⊗ₜ b) := by
  change (∫ t, M.inner (scalarRaw M μ a v t) (scalarRaw M μ b w t) ∂μ) = inner 𝕜 v w • (M.inner a b)
  rw [MeasureTheory.L2.inner_def]
  let L : 𝕜 →L[𝕜] B := (ContinuousLinearMap.id 𝕜 𝕜).smulRight (M.inner a b)
  have hL (r : 𝕜) : L r = r • (M.inner a b) := rfl
  rw [← hL]
  refine Eq.trans ?_ (L.integral_comp_comm (MeasureTheory.L2.integrable_inner (𝕜:=𝕜) v w))
  apply integral_congr_ae
  filter_upwards [scalarRaw_ae M μ a v,scalarRaw_ae M μ b w] with t hv hw
  rw [hv,hw,M.inner_smul_left,M.inner_smul,← mul_smul,hL,RCLike.inner_apply',RCLike.star_def]

theorem rawTensorLin_pair (x y : H ⊗[𝕜] M.V) :
    (Q).pair (rawTensorLin M μ x) (rawTensorLin M μ y) = (P).pair x y := by
  induction x with
  | tmul v a =>
    induction y with
    | tmul w b => exact rawTensorLin_pair_tmul M μ v w a b
    | add y z hy hz => rw [map_add (rawTensorLin M μ),map_add,map_add,hy,hz]
  | add x z hx hz =>
    rw [map_add (rawTensorLin M μ),(Q).pair_add_left,(P).pair_add_left,hx,hz]

def fromTensor : (P).toModule.V →L[𝕜] (Q).toModule.V :=
  (P).extend Q (rawTensorLin M μ) 1 zero_le_one (fun x => by rw [rawTensorLin_pair M μ,one_pow,one_mul])

theorem fromTensor_tmul (v : H) (a : M.V) :
    fromTensor M μ (HilbertTensor.tmul M H v a)=(Q).embed (scalarRaw M μ a v) :=
  (P).extend_embed Q (rawTensorLin M μ) 1 zero_le_one _ _

theorem fromTensor_inner (x y : (P).toModule.V) :
    (Q).toModule.inner (fromTensor M μ x) (fromTensor M μ y)=(P).toModule.inner x y := by
  refine isClosed_property ((P).denseRange_embed.prodMap (P).denseRange_embed)
    (isClosed_eq ((Q).continuous_inner.comp (((fromTensor M μ).continuous.comp continuous_fst).prodMk
      ((fromTensor M μ).continuous.comp continuous_snd))) (P).continuous_inner)
    (fun z => ?_) (x,y)
  change (Q).toModule.inner (fromTensor M μ ((P).embed z.1)) (fromTensor M μ ((P).embed z.2))=
    (P).toModule.inner ((P).embed z.1) ((P).embed z.2)
  change (Q).toModule.inner ((P).extend Q (rawTensorLin M μ) 1 zero_le_one _ ((P).embed z.1))
    ((P).extend Q (rawTensorLin M μ) 1 zero_le_one _ ((P).embed z.2))=_
  rw [(P).extend_embed,(P).extend_embed,(P).inner_embed,(Q).inner_embed]
  exact rawTensorLin_pair M μ z.1 z.2

theorem fromTensor_norm (x : (P).toModule.V) : ‖fromTensor M μ x‖=‖x‖ := by
  have h := congrArg norm (fromTensor_inner M μ x x)
  rw [(Q).toModule.inner_norm,(P).toModule.inner_norm] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem fromTensor_isometry : Isometry (fromTensor M μ) :=
  AddMonoidHomClass.isometry_of_norm (fromTensor M μ) (fromTensor_norm M μ)

private theorem embed_norm_le (x : (Q).X) : ‖(Q).embed x‖ ≤ ‖x‖ := by
  let v : Lp ℝ 2 μ := (Lp.memLp x).norm.toLp _
  have hv : ‖v‖=‖x‖ := by
    rw [Lp.norm_toLp,Lp.norm_def,eLpNorm_norm (fun t => x t) (Lp.aestronglyMeasurable x)]
  have he : ‖v‖^2=∫ t, ‖x t‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp x).norm)] with t ht
    change v t=‖x t‖ at ht
    rw [ht,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (norm_nonneg _)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [(Q).norm_embed_sq,← hv,he]
  change ‖∫ t, M.inner (x t) (x t) ∂μ‖ ≤ ∫ t, ‖x t‖^2 ∂μ
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (Eventually.of_forall fun _ => M.inner_norm _)

theorem continuous_embed : Continuous ((Q).embed) :=
  (LinearMap.mkContinuous (Q).embed 1 (fun x => (embed_norm_le M μ x).trans_eq (one_mul _).symm)).continuous

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
theorem scalarRaw_indicator (T : Set S) (hT : MeasurableSet T) (hf : μ T ≠ ∞) (a : M.V) :
    scalarRaw M μ a (indicatorConstLp 2 hT hf (1:𝕜))=indicatorConstLp 2 hT hf a := by
  apply Lp.ext
  filter_upwards [scalarRaw_ae M μ a (indicatorConstLp 2 hT hf (1:𝕜)),
    indicatorConstLp_coeFn (p:=2) (hs:=hT) (hμs:=hf) (c:=(1:𝕜)),
    indicatorConstLp_coeFn (p:=2) (hs:=hT) (hμs:=hf) (c:=a)] with t h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  by_cases ht : t∈T <;> simp [ht]

theorem fromTensor_surjective : Function.Surjective (fromTensor M μ) := by
  let C := Set.range (fromTensor M μ)
  have hclosed : IsClosed C := (fromTensor_isometry M μ).isClosedEmbedding.isClosed_range
  intro y
  change y∈C
  refine isClosed_property (Q).denseRange_embed hclosed (fun z => ?_) y
  refine Lp.induction ENNReal.ofNat_ne_top (fun x => (Q).embed x ∈ C) ?_ ?_
    (hclosed.preimage (continuous_embed M μ)) z
  · intro a T hT hf
    refine ⟨HilbertTensor.tmul M H (indicatorConstLp 2 hT hf.ne (1:𝕜)) a,?_⟩
    rw [fromTensor_tmul,scalarRaw_indicator,Lp.simpleFunc.coe_indicatorConst]
  · intro f g _ _ _ hf hg
    obtain ⟨x,hx⟩ := hf
    obtain ⟨y,hy⟩ := hg
    exact ⟨x+y,by rw [map_add,hx,hy,map_add]⟩

theorem rawTensorLin_right (x : H ⊗[𝕜] M.V) (b : B) :
    rawTensorLin M μ ((P).right b x)=(Q).right b (rawTensorLin M μ x) := by
  induction x with
  | tmul v a =>
    change scalarRaw M μ (M.right b a) v = (Q).right b (scalarRaw M μ a v)
    apply Lp.ext
    filter_upwards [scalarRaw_ae M μ (M.right b a) v,scalarRaw_ae M μ a v,rightCLM_ae M μ b (scalarRaw M μ a v)] with t h₁ h₂ h₃
    change ((Q).right b (scalarRaw M μ a v)) t = M.right b (scalarRaw M μ a v t) at h₃
    rw [h₁,h₃,h₂,map_smul]
  | add x y hx hy =>
    rw [map_add,map_add,map_add,map_add,hx,hy]

theorem fromTensor_right (x : (P).toModule.V) (b : B) :
    fromTensor M μ ((P).toModule.right b x)=(Q).toModule.right b (fromTensor M μ x) := by
  refine isClosed_property (P).denseRange_embed
    (isClosed_eq ((fromTensor M μ).continuous.comp ((P).toModule.right b).continuous)
      (((Q).toModule.right b).continuous.comp (fromTensor M μ).continuous)) (fun z => ?_) x
  change fromTensor M μ ((P).toModule.right b ((P).embed z)) = (Q).toModule.right b (fromTensor M μ ((P).embed z))
  rw [(P).right_embed]
  change (P).extend Q (rawTensorLin M μ) 1 zero_le_one _ ((P).embed ((P).right b z)) =
    (Q).toModule.right b ((P).extend Q (rawTensorLin M μ) 1 zero_le_one _ ((P).embed z))
  rw [(P).extend_embed,(P).extend_embed,(Q).right_embed,rawTensorLin_right]

end Bost.Criterion.Universal.L2GeneralTensor
