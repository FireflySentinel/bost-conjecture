module
public import Bost.Criterion.Universal.L2Module
public import Bost.Criterion.Universal.ScalarTensor
public import Bost.KK.Homomorphism
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace TensorProduct

namespace Bost.Criterion.Universal.L2Module
open Analytic Statement KK.RealCStar KK

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] {S : Type*} [MeasurableSpace S] (μ : Measure S)

local instance l2TensorRealB : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
local instance l2TensorScalarReal : NormedSpace ℝ 𝕜 := RCLike.toInnerProductSpaceReal.toNormedSpace
local instance l2TensorRealTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "M" => selfHilbertModule (𝕜:=𝕜) (B:=B)
local notation "H" => Lp 𝕜 2 μ
local notation "P" => Universal.pre (𝕜:=𝕜) B H
local notation "Q" => l2Pre M μ

def scalarRaw (a : B) : H →L[𝕜] Lp B 2 μ :=
  (((ContinuousLinearMap.id 𝕜 𝕜).smulRight a).compLpL 2 μ)

theorem scalarRaw_ae (a : B) (v : H) : (scalarRaw μ a v : S → B)=ᵐ[μ] fun t => v t • a :=
  ((ContinuousLinearMap.id 𝕜 𝕜).smulRight a).coeFn_compLpL v

def rawTensor : H →ₗ[𝕜] B →ₗ[𝕜] Lp B 2 μ where
  toFun v :=
    { toFun a := scalarRaw μ a v
      map_add' a b := by
        apply Lp.ext
        filter_upwards [scalarRaw_ae μ (a+b) v, scalarRaw_ae μ a v, scalarRaw_ae μ b v,
          Lp.coeFn_add (scalarRaw μ a v) (scalarRaw μ b v)] with t h₁ h₂ h₃ h₄
        rw [h₁,h₄,Pi.add_apply,h₂,h₃,smul_add]
      map_smul' r a := by
        apply Lp.ext
        filter_upwards [scalarRaw_ae μ (r • a) v,scalarRaw_ae μ a v,Lp.coeFn_smul r (scalarRaw μ a v)] with t h₁ h₂ h₃
        rw [RingHom.id_apply,h₁,h₃,Pi.smul_apply,h₂,smul_comm] }
  map_add' v w := LinearMap.ext fun a => (scalarRaw μ a).map_add v w
  map_smul' r v := LinearMap.ext fun a => (scalarRaw μ a).map_smul r v

def rawTensorLin : H ⊗[𝕜] B →ₗ[𝕜] Lp B 2 μ := TensorProduct.lift (rawTensor μ)

theorem rawTensorLin_tmul (v : H) (a : B) : rawTensorLin μ (v ⊗ₜ a)=scalarRaw μ a v := rfl

theorem rawTensorLin_pair_tmul (v w : H) (a b : B) :
    (Q).pair (rawTensorLin μ (v ⊗ₜ a)) (rawTensorLin μ (w ⊗ₜ b)) =
      (P).pair (v ⊗ₜ a) (w ⊗ₜ b) := by
  change (∫ t, star (scalarRaw μ a v t)*scalarRaw μ b w t ∂μ) = inner 𝕜 v w • (star a*b)
  rw [MeasureTheory.L2.inner_def]
  let L : 𝕜 →L[𝕜] B := (ContinuousLinearMap.id 𝕜 𝕜).smulRight (star a*b)
  have hL (r : 𝕜) : L r = r • (star a*b) := rfl
  rw [← hL]
  refine Eq.trans ?_ (L.integral_comp_comm (MeasureTheory.L2.integrable_inner (𝕜:=𝕜) v w))
  apply integral_congr_ae
  filter_upwards [scalarRaw_ae μ a v,scalarRaw_ae μ b w] with t hv hw
  rw [hv,hw,star_smul,smul_mul_smul_comm,hL,RCLike.inner_apply',RCLike.star_def]

theorem rawTensorLin_pair (x y : H ⊗[𝕜] B) :
    (Q).pair (rawTensorLin μ x) (rawTensorLin μ y) = (P).pair x y := by
  induction x with
  | tmul v a =>
    induction y with
    | tmul w b => exact rawTensorLin_pair_tmul μ v w a b
    | add y z hy hz => rw [map_add (rawTensorLin μ),map_add,map_add,hy,hz]
  | add x z hx hz =>
    rw [map_add (rawTensorLin μ),(Q).pair_add_left,(P).pair_add_left,hx,hz]

def fromTensor : (P).toModule.V →L[𝕜] (Q).toModule.V :=
  (P).extend Q (rawTensorLin μ) 1 zero_le_one (fun x => by rw [rawTensorLin_pair μ,one_pow,one_mul])

theorem fromTensor_tmul (v : H) (a : B) :
    fromTensor (B:=B) μ (Universal.tmul (𝕜:=𝕜) B H v a)=(Q).embed (scalarRaw μ a v) :=
  (P).extend_embed Q (rawTensorLin μ) 1 zero_le_one _ _

theorem fromTensor_inner (x y : (P).toModule.V) :
    (Q).toModule.inner (fromTensor (B:=B) μ x) (fromTensor (B:=B) μ y)=(P).toModule.inner x y := by
  refine isClosed_property ((P).denseRange_embed.prodMap (P).denseRange_embed)
    (isClosed_eq ((Q).continuous_inner.comp (((fromTensor (B:=B) μ).continuous.comp continuous_fst).prodMk
      ((fromTensor (B:=B) μ).continuous.comp continuous_snd))) (P).continuous_inner)
    (fun z => ?_) (x,y)
  change (Q).toModule.inner (fromTensor μ ((P).embed z.1)) (fromTensor μ ((P).embed z.2))=
    (P).toModule.inner ((P).embed z.1) ((P).embed z.2)
  change (Q).toModule.inner ((P).extend Q (rawTensorLin μ) 1 zero_le_one _ ((P).embed z.1))
    ((P).extend Q (rawTensorLin μ) 1 zero_le_one _ ((P).embed z.2))=_
  rw [(P).extend_embed,(P).extend_embed,(P).inner_embed,(Q).inner_embed]
  exact rawTensorLin_pair μ z.1 z.2

theorem fromTensor_norm (x : (P).toModule.V) : ‖fromTensor (B:=B) μ x‖=‖x‖ := by
  have h := congrArg norm (fromTensor_inner μ x x)
  rw [(Q).toModule.inner_norm,(P).toModule.inner_norm] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem fromTensor_isometry : Isometry (fromTensor (𝕜:=𝕜) (B:=B) μ) :=
  AddMonoidHomClass.isometry_of_norm (fromTensor (𝕜:=𝕜) (B:=B) μ) (fromTensor_norm μ)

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
  change ‖∫ t, star (x t)*x t ∂μ‖ ≤ ∫ t, ‖x t‖^2 ∂μ
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (Eventually.of_forall fun _ => CStarRing.norm_star_mul_self.trans (pow_two _).symm)

theorem continuous_embed : Continuous ((Q).embed) :=
  (LinearMap.mkContinuous (Q).embed 1 (fun x => (embed_norm_le μ x).trans_eq (one_mul _).symm)).continuous

theorem scalarRaw_indicator (T : Set S) (hT : MeasurableSet T) (hf : μ T ≠ ∞) (a : B) :
    scalarRaw μ a (indicatorConstLp 2 hT hf (1:𝕜))=indicatorConstLp 2 hT hf a := by
  apply Lp.ext
  filter_upwards [scalarRaw_ae μ a (indicatorConstLp 2 hT hf (1:𝕜)),
    indicatorConstLp_coeFn (p:=2) (hs:=hT) (hμs:=hf) (c:=(1:𝕜)),
    indicatorConstLp_coeFn (p:=2) (hs:=hT) (hμs:=hf) (c:=a)] with t h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  by_cases ht : t∈T <;> simp [ht]

theorem fromTensor_surjective : Function.Surjective (fromTensor (𝕜:=𝕜) (B:=B) μ) := by
  let C := Set.range (fromTensor (𝕜:=𝕜) (B:=B) μ)
  have hclosed : IsClosed C := (fromTensor_isometry (𝕜:=𝕜) (B:=B) μ).isClosedEmbedding.isClosed_range
  intro y
  change y∈C
  refine isClosed_property (Q).denseRange_embed hclosed (fun z => ?_) y
  refine Lp.induction ENNReal.ofNat_ne_top (fun x => (Q).embed x ∈ C) ?_ ?_
    (hclosed.preimage (continuous_embed μ)) z
  · intro a T hT hf
    refine ⟨Universal.tmul (𝕜:=𝕜) B H (indicatorConstLp 2 hT hf.ne (1:𝕜)) a,?_⟩
    rw [fromTensor_tmul,scalarRaw_indicator,Lp.simpleFunc.coe_indicatorConst]
  · intro f g _ _ _ hf hg
    obtain ⟨x,hx⟩ := hf
    obtain ⟨y,hy⟩ := hg
    exact ⟨x+y,by rw [map_add,hx,hy,map_add]⟩

theorem rawTensorLin_right (x : H ⊗[𝕜] B) (b : B) :
    rawTensorLin μ ((P).right b x)=(Q).right b (rawTensorLin μ x) := by
  induction x with
  | tmul v a =>
    change scalarRaw μ (a*b) v = (Q).right b (scalarRaw μ a v)
    apply Lp.ext
    filter_upwards [scalarRaw_ae μ (a*b) v,scalarRaw_ae μ a v,rightCLM_ae M μ b (scalarRaw μ a v)] with t h₁ h₂ h₃
    change ((Q).right b (scalarRaw μ a v)) t = (scalarRaw μ a v t)*b at h₃
    rw [h₁,h₃,h₂,smul_mul_assoc]
  | add x y hx hy =>
    rw [map_add,map_add,map_add,map_add,hx,hy]

theorem fromTensor_right (x : (P).toModule.V) (b : B) :
    fromTensor μ ((P).toModule.right b x)=(Q).toModule.right b (fromTensor μ x) := by
  refine isClosed_property (P).denseRange_embed
    (isClosed_eq ((fromTensor (𝕜:=𝕜) (B:=B) μ).continuous.comp ((P).toModule.right b).continuous)
      (((Q).toModule.right b).continuous.comp (fromTensor (𝕜:=𝕜) (B:=B) μ).continuous)) (fun z => ?_) x
  change fromTensor μ ((P).toModule.right b ((P).embed z)) = (Q).toModule.right b (fromTensor μ ((P).embed z))
  rw [(P).right_embed]
  change (P).extend Q (rawTensorLin μ) 1 zero_le_one _ ((P).embed ((P).right b z)) =
    (Q).toModule.right b ((P).extend Q (rawTensorLin μ) 1 zero_le_one _ ((P).embed z))
  rw [(P).extend_embed,(P).extend_embed,(Q).right_embed,rawTensorLin_right]

end Bost.Criterion.Universal.L2Module
