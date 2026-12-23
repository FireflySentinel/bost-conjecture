module
public import Bost.Criterion.Universal.L2Module

@[expose] public noncomputable section
open MeasureTheory Filter ContinuousLinearMap TopologicalSpace
open scoped ENNReal

namespace Bost.Criterion.Universal.L2Module
open Analytic Statement KK.RealCStar

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  (M N : HilbertModule 𝕜 B) {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S] [PseudoMetrizableSpace S] (μ : Measure S)
  (U : S → M.V →ₗᵢ[𝕜] N.V) (hU : Continuous fun z : S × M.V => U z.1 z.2)

local instance l2FamilyRealB : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
local instance l2FamilyRealTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "P" => l2Pre M μ
local notation "Q" => l2Pre N μ

include hU in
theorem pointwise_memLp (x : (P).X) : MemLp (fun t => U t (x t)) 2 μ := by
  have hm : AEStronglyMeasurable (fun t => U t (x t)) μ :=
    hU.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable x))
  exact (Lp.memLp x).norm.mono' hm (Eventually.of_forall fun t => le_of_eq ((U t).norm_map _))

def pointwise (x : (P).X) : (Q).X := (pointwise_memLp M N μ U hU x).toLp _
theorem pointwise_ae (x : (P).X) : (pointwise M N μ U hU x : S → N.V) =ᵐ[μ] fun t => U t (x t) :=
  MemLp.coeFn_toLp _

def pointwiseLin : (P).X →ₗ[𝕜] (Q).X where
  toFun := pointwise M N μ U hU
  map_add' x y := by
    apply Lp.ext
    filter_upwards [pointwise_ae M N μ U hU (x+y), pointwise_ae M N μ U hU x,
      pointwise_ae M N μ U hU y, Lp.coeFn_add x y,
      Lp.coeFn_add (pointwise M N μ U hU x) (pointwise M N μ U hU y)] with t h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,h₅,Pi.add_apply,Pi.add_apply,h₂,h₃,map_add]
  map_smul' r x := by
    apply Lp.ext
    filter_upwards [pointwise_ae M N μ U hU (r • x),pointwise_ae M N μ U hU x,Lp.coeFn_smul r x,
      Lp.coeFn_smul r (pointwise M N μ U hU x)] with t h₁ h₂ h₃ h₄
    rw [RingHom.id_apply,h₁,h₃,h₄,Pi.smul_apply,Pi.smul_apply,h₂,map_smul]

theorem pointwise_pair (h : ∀ t x y, N.inner (U t x) (U t y)=M.inner x y) (x y : (P).X) :
    (Q).pair (pointwiseLin M N μ U hU x) (pointwiseLin M N μ U hU y)=(P).pair x y := by
  apply integral_congr_ae
  filter_upwards [pointwise_ae M N μ U hU x,pointwise_ae M N μ U hU y] with t hx hy
  change N.inner (pointwise M N μ U hU x t) (pointwise M N μ U hU y t) = M.inner (x t) (y t)
  rw [hx,hy,h]

def pointwiseExtended (h : ∀ t x y, N.inner (U t x) (U t y)=M.inner x y) :
    (P).toModule.V →L[𝕜] (Q).toModule.V :=
  (P).extend Q (pointwiseLin M N μ U hU) 1 zero_le_one (fun x => by rw [pointwise_pair M N μ U hU h,one_pow,one_mul])

theorem pointwiseExtended_embed (h : ∀ t x y, N.inner (U t x) (U t y)=M.inner x y)
    (x : (P).X) : pointwiseExtended M N μ U hU h ((P).embed x) = (Q).embed (pointwise M N μ U hU x) :=
  (P).extend_embed Q (pointwiseLin M N μ U hU) 1 zero_le_one _ x

theorem pointwiseExtended_inner (h : ∀ t x y, N.inner (U t x) (U t y)=M.inner x y)
    (x y : (P).toModule.V) :
    (Q).toModule.inner (pointwiseExtended M N μ U hU h x) (pointwiseExtended M N μ U hU h y) =
      (P).toModule.inner x y := by
  refine isClosed_property ((P).denseRange_embed.prodMap (P).denseRange_embed)
    (isClosed_eq ((Q).continuous_inner.comp (((pointwiseExtended M N μ U hU h).continuous.comp continuous_fst).prodMk
      ((pointwiseExtended M N μ U hU h).continuous.comp continuous_snd))) (P).continuous_inner)
    (fun z => ?_) (x,y)
  change (Q).toModule.inner (pointwiseExtended M N μ U hU h ((P).embed z.1))
    (pointwiseExtended M N μ U hU h ((P).embed z.2))=(P).toModule.inner ((P).embed z.1) ((P).embed z.2)
  rw [pointwiseExtended_embed,pointwiseExtended_embed,(P).inner_embed,(Q).inner_embed]
  exact pointwise_pair M N μ U hU h z.1 z.2

theorem pointwise_right (h : ∀ t x b, U t (M.right b x)=N.right b (U t x))
    (b : B) (x : (P).X) :
    pointwise M N μ U hU (right M μ b x)=right N μ b (pointwise M N μ U hU x) := by
  apply Lp.ext
  filter_upwards [pointwise_ae M N μ U hU (right M μ b x),pointwise_ae M N μ U hU x,
    rightCLM_ae M μ b x,rightCLM_ae N μ b (pointwise M N μ U hU x)] with t h₁ h₂ h₃ h₄
  change right M μ b x t=M.right b (x t) at h₃
  change right N μ b (pointwise M N μ U hU x) t=N.right b (pointwise M N μ U hU x t) at h₄
  rw [h₁,h₃,h₄,h₂,h]

theorem pointwiseExtended_right
    (hi : ∀ t x y, N.inner (U t x) (U t y)=M.inner x y)
    (h : ∀ t x b, U t (M.right b x)=N.right b (U t x))
    (b : B) (x : (P).toModule.V) :
    pointwiseExtended M N μ U hU hi ((P).toModule.right b x) =
      (Q).toModule.right b (pointwiseExtended M N μ U hU hi x) := by
  refine isClosed_property (P).denseRange_embed
    (isClosed_eq ((pointwiseExtended M N μ U hU hi).continuous.comp ((P).toModule.right b).continuous)
      (((Q).toModule.right b).continuous.comp (pointwiseExtended M N μ U hU hi).continuous)) (fun z => ?_) x
  change pointwiseExtended M N μ U hU hi ((P).toModule.right b ((P).embed z)) =
    (Q).toModule.right b (pointwiseExtended M N μ U hU hi ((P).embed z))
  rw [(P).right_embed,pointwiseExtended_embed,pointwiseExtended_embed,(Q).right_embed,pointwise_right M N μ U hU h]

variable (U' : S → N.V →ₗᵢ[𝕜] M.V) (hU' : Continuous fun z : S × N.V => U' z.1 z.2)

theorem pointwise_inverse
    (h : ∀ t, Function.LeftInverse (U' t) (U t)) (x : (P).X) :
    pointwise N M μ U' hU' (pointwise M N μ U hU x)=x := by
  apply Lp.ext
  filter_upwards [pointwise_ae N M μ U' hU' (pointwise M N μ U hU x),pointwise_ae M N μ U hU x] with t h₁ h₂
  rw [h₁,h₂,h t]

theorem pointwiseExtended_inverse
    (hi : ∀ t x y, N.inner (U t x) (U t y)=M.inner x y)
    (hi' : ∀ t x y, M.inner (U' t x) (U' t y)=N.inner x y)
    (h : ∀ t, Function.LeftInverse (U' t) (U t)) :
    Function.LeftInverse (pointwiseExtended N M μ U' hU' hi') (pointwiseExtended M N μ U hU hi) := by
  intro x
  refine isClosed_property (P).denseRange_embed
    (isClosed_eq ((pointwiseExtended N M μ U' hU' hi').continuous.comp
      (pointwiseExtended M N μ U hU hi).continuous) continuous_id) (fun z => ?_) x
  change pointwiseExtended N M μ U' hU' hi' (pointwiseExtended M N μ U hU hi ((P).embed z))=(P).embed z
  rw [pointwiseExtended_embed,pointwiseExtended_embed,pointwise_inverse M N μ U hU U' hU' h]

end Bost.Criterion.Universal.L2Module
