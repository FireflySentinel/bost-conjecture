module

public import Bost.Criterion.Haar.CompactGreenJulgKernel
public import Bost.Criterion.Universal.L2Module
public import Bost.KK.Homomorphism
public import Bost.KK.RealCStar.Adjointable
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic Statement KK.RealCStar ContinuousLinearMap

variable {𝕜 : Type} {B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)]

theorem greenInner_orderBound (M : HilbertModule 𝕜 B) (x y : M.V) {c : ℝ}
    (hc : 0 < c) (hy : ‖y‖^2 ≤ c) :
    IsPos ((c : 𝕜) • M.inner x x - star (M.inner y x) * M.inner y x) := by
  let D := M.adjointable
  let : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
  let : StarModule ℝ D := ⟨fun r T => by
    change star ((r : 𝕜) • T) = (r : 𝕜) • star T
    rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]⟩
  let T : D := M.adjointableRankOne y y
  have hT : IsSelfAdjoint T := by
    apply Subtype.ext
    exact (M.isAdjoint_star T).unique (M.isAdjoint_rankOne y y)
  have hTn : ‖T‖ ≤ c := by
    refine ContinuousLinearMap.opNorm_le_bound _ hc.le fun z => ?_
    change ‖M.rankOne y y z‖ ≤ c * ‖z‖
    rw [M.rankOne_apply]
    calc
      _ ≤ ‖M.inner y z‖ * ‖y‖ := M.right_bound _ _
      _ ≤ (‖y‖ * ‖z‖) * ‖y‖ := mul_le_mul_of_nonneg_right (M.inner_bound _ _) (norm_nonneg _)
      _ = ‖y‖^2 * ‖z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  let R : D := algebraMap ℝ D c - T
  have hR : IsSelfAdjoint R := (IsSelfAdjoint.algebraMap D (IsSelfAdjoint.all c)).sub hT
  have hn : ‖algebraMap ℝ D c - R‖ ≤ c := by simpa only [R,sub_sub_cancel] using hTn
  obtain ⟨S,hS,hSS,_,_⟩ := exists_sqrt_of_norm_sub_le hR hc hn
  have hp : IsPos R := ⟨S,by rw [hS.star_eq,hSS]⟩
  have hi := (adjointable_isPos_iff_inner M R hR).mp hp x
  change IsPos (M.inner x (((c : 𝕜) • x) - M.rankOne y y x)) at hi
  rw [M.inner_sub_right,M.inner_smul,M.rankOne_apply,M.inner_right,← M.inner_star y x] at hi
  exact hi

open MeasureTheory MeasureTheory.Measure Filter Universal.L2Module

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

local instance greenCoeffReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
local instance greenCoeffRealTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

abbrev greenRegularModule : HilbertModule 𝕜 B := l2Module (selfHilbertModule (𝕜 := 𝕜) (B := B)) μ

def greenContinuousEmbed : C(G,B) →ₗ[𝕜] (greenRegularModule (𝕜 := 𝕜) (B := B) μ).V :=
  (l2Pre (selfHilbertModule (𝕜 := 𝕜) (B := B)) μ).embed.comp (ContinuousMap.toLp 2 μ 𝕜).toLinearMap

theorem greenContinuousEmbed_inner (b d : C(G,B)) :
    (greenRegularModule μ).inner (greenContinuousEmbed (𝕜 := 𝕜) μ b) (greenContinuousEmbed μ d) =
      ∫ t, star (b t) * d t ∂μ := by
  change (l2Pre (selfHilbertModule (𝕜 := 𝕜) (B := B)) μ).toModule.inner
    ((l2Pre (selfHilbertModule (𝕜 := 𝕜) (B := B)) μ).embed (ContinuousMap.toLp 2 μ 𝕜 b))
    ((l2Pre (selfHilbertModule (𝕜 := 𝕜) (B := B)) μ).embed (ContinuousMap.toLp 2 μ 𝕜 d)) = _
  rw [Bost.KK.Fiber.PreHilbert.inner_embed]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := 𝕜) b,
    ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := 𝕜) d] with t hb hd
  change star ((ContinuousMap.toLp 2 μ 𝕜 b) t) * (ContinuousMap.toLp 2 μ 𝕜 d) t = _
  rw [hb,hd]

def greenRightCoefficient (b : C(G,B)) (d : B) : C(G,B) :=
  ⟨fun t => b t * d,b.continuous.mul continuous_const⟩

theorem greenContinuousEmbed_right (b : C(G,B)) (d : B) :
    (greenRegularModule (𝕜 := 𝕜) μ).right d (greenContinuousEmbed μ b) =
      greenContinuousEmbed μ (greenRightCoefficient b d) := by
  let M := selfHilbertModule (𝕜 := 𝕜) (B := B)
  let P := l2Pre M μ
  let x := ContinuousMap.toLp 2 μ 𝕜 b
  let y := ContinuousMap.toLp 2 μ 𝕜 (greenRightCoefficient b d)
  change P.toModule.right d (P.embed x) = P.embed y
  rw [P.right_embed]
  apply congrArg (fun z : P.X => P.embed z)
  apply Lp.ext
  filter_upwards [rightCLM_ae M μ d x, ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := 𝕜) b,
    ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := 𝕜) (greenRightCoefficient b d)] with t hr hx hy
  change rightCLM M μ d x t = y t
  change rightCLM M μ d x t = x t * d at hr
  rw [hr,hx,hy]
  rfl

theorem greenContinuousEmbed_norm_le (b : C(G,B)) : ‖greenContinuousEmbed (𝕜 := 𝕜) μ b‖ ≤ ‖b‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← (greenRegularModule μ).inner_norm,greenContinuousEmbed_inner]
  calc
    _ ≤ ∫ t, ‖star (b t) * b t‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : G, ‖b‖^2 ∂μ := integral_mono
      ((b.continuous.star.mul b.continuous).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _) fun t => by
        rw [CStarRing.norm_star_mul_self,← pow_two]
        exact pow_le_pow_left₀ (norm_nonneg _) (b.norm_coe_le_norm t) 2
    _ = ‖b‖^2 := by rw [integral_const,probReal_univ,one_smul]

def greenKernelIntegral (K : C(G × G,B)) (b : C(G,B)) : C(G,B) := by
  refine ⟨fun s => ∫ t, K (s,t) * b t ∂μ,?_⟩
  rw [continuous_iff_continuousAt]
  intro s
  apply continuousAt_of_dominated (bound := fun _ : G => ‖K‖ * ‖b‖)
  · exact Eventually.of_forall fun y =>
      ((K.continuous.comp (continuous_const.prodMk continuous_id)).mul b.continuous).aestronglyMeasurable
  · exact Eventually.of_forall fun y => Eventually.of_forall fun t =>
      (norm_mul_le _ _).trans (mul_le_mul (K.norm_coe_le_norm (y,t)) (b.norm_coe_le_norm t)
        (norm_nonneg _) (norm_nonneg _))
  · exact integrable_const _
  · exact Eventually.of_forall fun t =>
      ((K.continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt

def greenKernelRow (K : C(G × G,B)) (s : G) : C(G,B) :=
  ⟨fun t => star (K (s,t)),(K.continuous.comp (continuous_const.prodMk continuous_id)).star⟩

omit [CompleteSpace B] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem greenKernelRow_norm_le (K : C(G × G,B)) (s : G) : ‖greenKernelRow K s‖ ≤ ‖K‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change ‖star (K (s,t))‖ ≤ ‖K‖
  rw [norm_star]
  exact K.norm_coe_le_norm (s,t)

theorem greenKernelIntegral_bound (K : C(G × G,B)) (b : C(G,B)) {c : ℝ}
    (hc : 0 < c) (hK : ‖K‖^2 ≤ c) :
    ‖greenContinuousEmbed (𝕜 := 𝕜) μ (greenKernelIntegral (𝕜 := 𝕜) μ K b)‖^2 ≤
      c * ‖greenContinuousEmbed (𝕜 := 𝕜) μ b‖^2 := by
  let M := greenRegularModule (𝕜 := 𝕜) (B := B) μ
  let a := greenContinuousEmbed (𝕜 := 𝕜) μ b
  let f := greenKernelIntegral (𝕜 := 𝕜) μ K b
  let d := greenContinuousEmbed (𝕜 := 𝕜) μ f
  let p := (c : 𝕜) • M.inner a a
  have hi (s : G) : M.inner (greenContinuousEmbed (𝕜 := 𝕜) μ (greenKernelRow K s)) a = f s := by
    rw [greenContinuousEmbed_inner]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change star (star (K (s,t))) * b t = K (s,t) * b t
      rw [star_star]
  have hpos (s : G) : IsPos (p - star (f s) * f s) := by
    let y := greenContinuousEmbed (𝕜 := 𝕜) μ (greenKernelRow K s)
    have h := (greenContinuousEmbed_norm_le (𝕜 := 𝕜) μ (greenKernelRow K s)).trans (greenKernelRow_norm_le K s)
    have hn : ‖y‖^2 ≤ c := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hK
    have hp := greenInner_orderBound M a y hc hn
    rwa [hi s] at hp
  have hf : Integrable (fun s => star (f s) * f s) μ :=
    (f.continuous.star.mul f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : IsPos (∫ s, p - star (f s) * f s ∂μ) :=
    integral_isPos (Fact.out : IsCStar 𝕜 B) _ ((integrable_const p).sub hf) (Eventually.of_forall hpos)
  have hsub : IsPos (p - M.inner d d) := by
    change IsPos (p - (greenRegularModule (𝕜 := 𝕜) μ).inner
      (greenContinuousEmbed (𝕜 := 𝕜) μ f) (greenContinuousEmbed (𝕜 := 𝕜) μ f))
    rw [greenContinuousEmbed_inner]
    simpa only [integral_sub (integrable_const p) hf,integral_const,probReal_univ,one_smul] using hI
  have hn := IsPos.norm_le (Fact.out : IsCStar 𝕜 B) (M.inner_positive d) hsub
  change ‖M.inner d d‖ ≤ ‖(c : 𝕜) • M.inner a a‖ at hn
  rw [M.inner_norm,norm_smul,RCLike.norm_ofReal,abs_of_nonneg hc.le,M.inner_norm] at hn
  exact hn

theorem greenKernelIntegral_norm_le (K : C(G × G,B)) (b : C(G,B)) :
    ‖greenContinuousEmbed (𝕜 := 𝕜) μ (greenKernelIntegral (𝕜 := 𝕜) μ K b)‖ ≤
      ‖K‖ * ‖greenContinuousEmbed (𝕜 := 𝕜) μ b‖ := by
  rcases eq_or_lt_of_le (norm_nonneg K) with h|h
  · have hK : K = 0 := norm_eq_zero.mp h.symm
    subst K
    have hz : greenKernelIntegral (𝕜 := 𝕜) μ 0 b = 0 := ContinuousMap.ext fun s => by
      change (∫ t, (0 : B) * b t ∂μ) = 0
      simp
    rw [hz,map_zero,norm_zero,norm_zero,zero_mul]
  · apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [mul_pow]
    exact greenKernelIntegral_bound (𝕜 := 𝕜) μ K b (pow_pos h 2) le_rfl

def greenKernelIntegralLinear (K : C(G × G,B)) : C(G,B) →ₗ[𝕜] C(G,B) where
  toFun := greenKernelIntegral (𝕜 := 𝕜) μ K
  map_add' b d := ContinuousMap.ext fun s => by
    change (∫ t, K (s,t) * (b t + d t) ∂μ) = (∫ t, K (s,t) * b t ∂μ) + (∫ t, K (s,t) * d t ∂μ)
    simp only [mul_add]
    have hb : Continuous (fun t => K (s,t) * b t) :=
      (K.continuous.comp (continuous_const.prodMk continuous_id)).mul b.continuous
    have hd : Continuous (fun t => K (s,t) * d t) :=
      (K.continuous.comp (continuous_const.prodMk continuous_id)).mul d.continuous
    exact integral_add (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' r b := ContinuousMap.ext fun s => by
    change (∫ t, K (s,t) * (r • b t) ∂μ) = r • (∫ t, K (s,t) * b t ∂μ)
    simp only [mul_smul_comm,integral_smul]

def greenKernelIntegralInKernel (b : C(G,B)) : C(G × G,B) →ₗ[𝕜] C(G,B) where
  toFun K := greenKernelIntegral (𝕜 := 𝕜) μ K b
  map_add' K L := ContinuousMap.ext fun s => by
    change (∫ t, (K (s,t) + L (s,t)) * b t ∂μ) = (∫ t, K (s,t) * b t ∂μ) + (∫ t, L (s,t) * b t ∂μ)
    simp only [add_mul]
    have hK : Continuous (fun t => K (s,t) * b t) :=
      (K.continuous.comp (continuous_const.prodMk continuous_id)).mul b.continuous
    have hL : Continuous (fun t => L (s,t) * b t) :=
      (L.continuous.comp (continuous_const.prodMk continuous_id)).mul b.continuous
    exact integral_add (hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' r K := ContinuousMap.ext fun s => by
    change (∫ t, (r • K (s,t)) * b t ∂μ) = r • (∫ t, K (s,t) * b t ∂μ)
    simp only [smul_mul_assoc,integral_smul]

def greenKernelStar (K : C(G × G,B)) : C(G × G,B) :=
  ⟨fun p => star (K (p.2,p.1)),(K.continuous.comp (continuous_snd.prodMk continuous_fst)).star⟩

def greenRankKernel (a b : C(G,B)) : C(G × G,B) :=
  ⟨fun p => a p.1 * star (b p.2),
    (a.continuous.comp continuous_fst).mul (b.continuous.comp continuous_snd).star⟩

omit [StarModule 𝕜 B] [Fact (IsCStar 𝕜 B)] in
theorem greenKernelIntegral_rank (a b d : C(G,B)) :
    greenKernelIntegral (𝕜 := 𝕜) μ (greenRankKernel a b) d =
      greenRightCoefficient a (∫ t, star (b t) * d t ∂μ) := by
  apply ContinuousMap.ext
  intro s
  let L := (ContinuousLinearMap.mul 𝕜 B (a s)).restrictScalars ℝ
  have hc : Continuous (fun t => star (b t) * d t) := b.continuous.star.mul d.continuous
  have hb : Integrable (fun t => star (b t) * d t) μ := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  change (∫ t, (a s * star (b t)) * d t ∂μ) = L (∫ t, star (b t) * d t ∂μ)
  rw [← L.integral_comp_comm hb]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_assoc _ _ _)

private def greenStarRealCLM : B →L[ℝ] B where
  toFun := star
  map_add' := star_add
  map_smul' r b := by
    rw [RingHom.id_apply,RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.real_smul_eq_coe_smul (K := 𝕜),star_smul,RCLike.star_def,RCLike.conj_ofReal]
  cont := continuous_star

omit [Fact (IsCStar 𝕜 B)] in
theorem greenKernelIntegral_adjoint (K : C(G × G,B)) (b d : C(G,B)) :
    (∫ s, star (greenKernelIntegral (𝕜 := 𝕜) μ K b s) * d s ∂μ) =
      ∫ t, star (b t) * greenKernelIntegral (𝕜 := 𝕜) μ (greenKernelStar K) d t ∂μ := by
  let f := fun p : G × G => star (b p.2) * star (K (p.1,p.2)) * d p.1
  have hc : Continuous f := ((b.continuous.comp continuous_snd).star.mul K.continuous.star).mul
    (d.continuous.comp continuous_fst)
  have hf : Integrable f (μ.prod μ) := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ s, ∫ t, f (s,t) ∂μ ∂μ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      let L := (((ContinuousLinearMap.mul 𝕜 B).flip (d s)).restrictScalars ℝ).comp
        (greenStarRealCLM (𝕜 := 𝕜) (B := B))
      have hcb : Continuous (fun t => K (s,t) * b t) :=
        (K.continuous.comp (continuous_const.prodMk continuous_id)).mul b.continuous
      have hb : Integrable (fun t => K (s,t) * b t) μ := hcb.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      change L (∫ t, K (s,t) * b t ∂μ) = _
      rw [← L.integral_comp_comm hb]
      exact integral_congr_ae (Eventually.of_forall fun t => by
        change star (K (s,t) * b t) * d s = star (b t) * star (K (s,t)) * d s
        rw [star_mul])
    _ = ∫ t, ∫ s, f (s,t) ∂μ ∂μ := integral_integral_swap hf
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro t
      let L := (ContinuousLinearMap.mul 𝕜 B (star (b t))).restrictScalars ℝ
      have hcd : Continuous (fun s => star (K (s,t)) * d s) :=
        (K.continuous.comp (continuous_id.prodMk continuous_const)).star.mul d.continuous
      have hd : Integrable (fun s => star (K (s,t)) * d s) μ := hcd.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      change _ = L (∫ s, star (K (s,t)) * d s ∂μ)
      rw [← L.integral_comp_comm hd]
      exact integral_congr_ae (Eventually.of_forall fun s => mul_assoc _ _ _)

section Completion

variable [Group G] [IsTopologicalGroup G] [T2Space G] [μ.WeaklyRegular]

theorem greenContinuousEmbed_dense : DenseRange (greenContinuousEmbed (𝕜 := 𝕜) (B := B) μ) := by
  let M := selfHilbertModule (𝕜 := 𝕜) (B := B)
  let P := l2Pre M μ
  have hP : DenseRange P.embed := P.denseRange_embed
  have hι : Continuous P.embed := by
    refine (LinearMap.mkContinuous P.embed 1 (fun x => ?_)).continuous
    rw [one_mul]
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
    rw [P.norm_embed_sq,← hv,he]
    change ‖∫ t, M.inner (x t) (x t) ∂μ‖ ≤ ∫ t, ‖x t‖^2 ∂μ
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun t => M.inner_norm (x t)))
  have hd : DenseRange (ContinuousMap.toLp 2 μ 𝕜 : C(G,B) →L[𝕜] Lp B 2 μ) :=
    ContinuousMap.toLp_denseRange B μ 𝕜 (by norm_num)
  exact hP.comp hd hι

def greenKernelOperator (K : C(G × G,B)) : (greenRegularModule (𝕜 := 𝕜) (B := B) μ).V →L[𝕜]
    (greenRegularModule (𝕜 := 𝕜) (B := B) μ).V :=
  ((greenContinuousEmbed (𝕜 := 𝕜) μ).comp (greenKernelIntegralLinear μ K)).extendOfNorm
    (greenContinuousEmbed (𝕜 := 𝕜) μ)

theorem greenKernelOperator_embed (K : C(G × G,B)) (b : C(G,B)) :
    greenKernelOperator (𝕜 := 𝕜) μ K (greenContinuousEmbed μ b) =
      greenContinuousEmbed μ (greenKernelIntegral (𝕜 := 𝕜) μ K b) :=
  LinearMap.extendOfNorm_eq (f := (greenContinuousEmbed (𝕜 := 𝕜) μ).comp (greenKernelIntegralLinear μ K))
    (e := greenContinuousEmbed (𝕜 := 𝕜) μ) (greenContinuousEmbed_dense (𝕜 := 𝕜) μ)
    ⟨‖K‖,greenKernelIntegral_norm_le (𝕜 := 𝕜) μ K⟩ b

theorem greenKernelOperator_norm_le (K : C(G × G,B)) : ‖greenKernelOperator (𝕜 := 𝕜) μ K‖ ≤ ‖K‖ :=
  LinearMap.opNorm_extendOfNorm_le (f := (greenContinuousEmbed (𝕜 := 𝕜) μ).comp (greenKernelIntegralLinear μ K))
    (e := greenContinuousEmbed (𝕜 := 𝕜) μ) (greenContinuousEmbed_dense (𝕜 := 𝕜) μ) (norm_nonneg K)
    (greenKernelIntegral_norm_le (𝕜 := 𝕜) μ K)

def greenKernelOperatorLinear : C(G × G,B) →L[𝕜] ((greenRegularModule (𝕜 := 𝕜) (B := B) μ).V →L[𝕜]
    (greenRegularModule (𝕜 := 𝕜) (B := B) μ).V) :=
  ({ toFun := greenKernelOperator (𝕜 := 𝕜) μ
     map_add' K L := by
       apply ContinuousLinearMap.ext
       refine isClosed_property (greenContinuousEmbed_dense (𝕜 := 𝕜) (B := B) μ)
         (isClosed_eq (greenKernelOperator (𝕜 := 𝕜) μ (K+L)).continuous
           ((greenKernelOperator (𝕜 := 𝕜) μ K).continuous.add (greenKernelOperator (𝕜 := 𝕜) μ L).continuous))
         fun b => ?_
       change greenKernelOperator (𝕜 := 𝕜) μ (K+L) (greenContinuousEmbed μ b) =
         greenKernelOperator μ K (greenContinuousEmbed μ b) + greenKernelOperator μ L (greenContinuousEmbed μ b)
       rw [greenKernelOperator_embed,greenKernelOperator_embed,greenKernelOperator_embed,← map_add]
       exact congrArg (greenContinuousEmbed (𝕜 := 𝕜) μ) (map_add (greenKernelIntegralInKernel μ b) K L)
     map_smul' r K := by
       apply ContinuousLinearMap.ext
       refine isClosed_property (greenContinuousEmbed_dense (𝕜 := 𝕜) (B := B) μ)
         (isClosed_eq (greenKernelOperator (𝕜 := 𝕜) μ (r • K)).continuous
           ((greenKernelOperator (𝕜 := 𝕜) μ K).continuous.const_smul r)) fun b => ?_
       change greenKernelOperator (𝕜 := 𝕜) μ (r • K) (greenContinuousEmbed μ b) =
         r • greenKernelOperator μ K (greenContinuousEmbed μ b)
       rw [greenKernelOperator_embed,greenKernelOperator_embed,← map_smul]
       exact congrArg (greenContinuousEmbed (𝕜 := 𝕜) μ) (map_smul (greenKernelIntegralInKernel μ b) r K) } :
      C(G × G,B) →ₗ[𝕜] ((greenRegularModule (𝕜 := 𝕜) (B := B) μ).V →L[𝕜]
      (greenRegularModule (𝕜 := 𝕜) (B := B) μ).V)).mkContinuous 1 fun K => by
        rw [one_mul]
        exact greenKernelOperator_norm_le (𝕜 := 𝕜) μ K

theorem greenKernelOperator_isAdjoint (K : C(G × G,B)) : (greenRegularModule (𝕜 := 𝕜) μ).IsAdjoint
    (greenKernelOperator μ K) (greenKernelOperator μ (greenKernelStar K)) := by
  let M := greenRegularModule (𝕜 := 𝕜) (B := B) μ
  let T := greenKernelOperator (𝕜 := 𝕜) μ K
  let S := greenKernelOperator (𝕜 := 𝕜) μ (greenKernelStar K)
  have he := greenContinuousEmbed_dense (𝕜 := 𝕜) (B := B) μ
  intro x y
  change M.inner (T x) y = M.inner x (S y)
  refine isClosed_property (he.prodMap he) (isClosed_eq
    (M.continuous_pairing.comp ((T.continuous.comp continuous_fst).prodMk continuous_snd))
    (M.continuous_pairing.comp (continuous_fst.prodMk (S.continuous.comp continuous_snd))))
    (fun z => ?_) (x,y)
  change M.inner (T (greenContinuousEmbed μ z.1)) (greenContinuousEmbed μ z.2) =
    M.inner (greenContinuousEmbed μ z.1) (S (greenContinuousEmbed μ z.2))
  dsimp only [T,S]
  rw [greenKernelOperator_embed,greenKernelOperator_embed]
  change (greenRegularModule (𝕜 := 𝕜) μ).inner _ _ = (greenRegularModule (𝕜 := 𝕜) μ).inner _ _
  rw [greenContinuousEmbed_inner,greenContinuousEmbed_inner]
  exact greenKernelIntegral_adjoint (𝕜 := 𝕜) μ K z.1 z.2

def greenKernelAdjointable (K : C(G × G,B)) : (greenRegularModule (𝕜 := 𝕜) (B := B) μ).adjointable :=
  ⟨greenKernelOperator μ K,greenKernelOperator μ (greenKernelStar K),greenKernelOperator_isAdjoint μ K⟩

theorem greenKernelOperator_rank (a b : C(G,B)) : greenKernelOperator (𝕜 := 𝕜) μ (greenRankKernel a b) =
    (greenRegularModule (𝕜 := 𝕜) μ).rankOne (greenContinuousEmbed μ a) (greenContinuousEmbed μ b) := by
  let M := greenRegularModule (𝕜 := 𝕜) (B := B) μ
  let T := greenKernelOperator (𝕜 := 𝕜) μ (greenRankKernel a b)
  let R := M.rankOne (greenContinuousEmbed μ a) (greenContinuousEmbed μ b)
  apply ContinuousLinearMap.ext
  refine isClosed_property (greenContinuousEmbed_dense (𝕜 := 𝕜) (B := B) μ)
    (isClosed_eq T.continuous R.continuous) fun d => ?_
  change T (greenContinuousEmbed μ d) = R (greenContinuousEmbed μ d)
  dsimp only [T,R]
  rw [greenKernelOperator_embed,greenKernelIntegral_rank,M.rankOne_apply]
  change greenContinuousEmbed μ _ = (greenRegularModule (𝕜 := 𝕜) μ).right _ (greenContinuousEmbed μ a)
  rw [greenContinuousEmbed_inner,greenContinuousEmbed_right]

end Completion

end Bost.Criterion.Haar
