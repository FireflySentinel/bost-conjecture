module
public import Bost.Criterion.Universal.L2Module
public import Bost.Criterion.Universal.StabilizationModule
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Bost.Analytic.KasparovCycle
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap
open scoped ENNReal NNReal

namespace Bost.Criterion.Universal.L2Module

open Analytic Statement KK.RealCStar

section DenseOrbits
variable {G X Y : Type*} [TopologicalSpace G] [TopologicalSpace X] [PseudoEMetricSpace Y]

theorem continuous_isometric_orbit_of_dense (i : X → Y) (hi : Continuous i) (hd : DenseRange i)
    (U : G → Y → Y) (hU : ∀ g, Isometry (U g)) (V : G → X → X)
    (hV : ∀ x, Continuous fun g => V g x) (h : ∀ g x, U g (i x)=i (V g x)) (y : Y) :
    Continuous fun g => U g y := by
  have hc (z : Y) (hz : z ∈ Set.range i) : Continuous fun g => U g z := by
    obtain ⟨x,rfl⟩ := hz
    exact (hi.comp (hV x)).congr (fun g => (h g x).symm)
  have hh := continuous_prod_of_dense_continuous_lipschitzWith'
    (fun p : G × Y => U p.1 p.2) 1 hd (fun g => (hU g).lipschitzWith) hc
  exact hh.comp (continuous_id.prodMk continuous_const)

end DenseOrbits

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] {G : Type*} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
  {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)
  (μ : Measure G) [IsMulLeftInvariant μ]

local instance l2ActionRealB : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
local instance l2ActionRealTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local notation "M" => E.hilbert
local notation "P" => l2Pre (M) μ
local notation "V" => Lp (HilbertModule.V E.hilbert) 2 μ

def shift (g : G) : V →ₗᵢ[𝕜] V :=
  Lp.compMeasurePreservingₗᵢ 𝕜 (fun t => g⁻¹*t) (measurePreserving_mul_left μ g⁻¹)

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SecondCountableTopology G] [T2Space G] in
theorem shift_ae (g : G) (x : V) :
    (shift E μ g x : G → (M).V) =ᵐ[μ] fun t => x (g⁻¹*t) :=
  Lp.coeFn_compMeasurePreserving _ _

def actionRaw (g : G) : V →L[𝕜] V :=
  ((E.act g).toLinearIsometry.toContinuousLinearMap.compLpL 2 μ).comp (shift E μ g).toContinuousLinearMap

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SecondCountableTopology G] [T2Space G] in
theorem actionRaw_ae (g : G) (x : V) :
    (actionRaw E μ g x : G → (M).V) =ᵐ[μ] fun t => E.act g (x (g⁻¹*t)) := by
  exact ((E.act g).toLinearIsometry.toContinuousLinearMap.coeFn_compLpL (shift E μ g x)).trans
    ((shift_ae E μ g x).mono fun t ht => congrArg (E.act g) ht)

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SecondCountableTopology G] [T2Space G] in
theorem actionRaw_one (x : V) : actionRaw E μ 1 x=x := by
  apply Lp.ext
  filter_upwards [actionRaw_ae E μ 1 x] with t ht
  rw [ht,inv_one,one_mul,E.act_one]

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SecondCountableTopology G] [T2Space G] in
theorem actionRaw_mul (g k : G) (x : V) : actionRaw E μ (g*k) x=actionRaw E μ g (actionRaw E μ k x) := by
  apply Lp.ext
  filter_upwards [actionRaw_ae E μ (g*k) x,actionRaw_ae E μ g (actionRaw E μ k x),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (actionRaw_ae E μ k x)]
    with t h₁ h₂ h₃
  rw [h₁,h₂,h₃,mul_inv_rev,mul_assoc,E.act_mul]

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SecondCountableTopology G] [T2Space G] in
theorem actionRaw_right (g : G) (x : V) (b : B) :
    actionRaw E μ g (right (M) μ b x)=right (M) μ (β g b) (actionRaw E μ g x) := by
  apply Lp.ext
  filter_upwards [actionRaw_ae E μ g (right (M) μ b x),actionRaw_ae E μ g x,
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (rightCLM_ae (M) μ b x),
    rightCLM_ae (M) μ (β g b) (actionRaw E μ g x)] with t h₁ h₂ h₃ h₄
  change ((right (M) μ b x) : G → (M).V) (g⁻¹*t)=(M).right b (x (g⁻¹*t)) at h₃
  change ((right (M) μ (β g b) (actionRaw E μ g x)) : G → (M).V) t =
    (M).right (β g b) (actionRaw E μ g x t) at h₄
  rw [h₁,h₃,h₄,h₂,E.act_right]

def coeffCLM (g : G) : B →L[𝕜] B :=
  ({ toFun := β g
     map_add' := map_add (β g)
     map_smul' := β.map_smul g } : B →ₗ[𝕜] B).mkContinuous 1
       fun b => (β.norm_apply g b).le.trans_eq (one_mul _).symm

omit [SecondCountableTopology G] [T2Space G] in
theorem actionRaw_pair (g : G) (x y : V) :
    (P).pair (actionRaw E μ g x) (actionRaw E μ g y)=β g ((P).pair x y) := by
  let L := coeffCLM (β:=β) g
  have h₁ : (∫ t, (M).inner (actionRaw E μ g x t) (actionRaw E μ g y t) ∂μ)=
      ∫ t, L ((M).inner (x (g⁻¹*t)) (y (g⁻¹*t))) ∂μ := by
    apply integral_congr_ae
    filter_upwards [actionRaw_ae E μ g x,actionRaw_ae E μ g y] with t hx hy
    rw [hx,hy,E.act_inner]
    rfl
  change _ = L (∫ t, (M).inner (x t) (y t) ∂μ)
  refine h₁.trans ?_
  rw [show (fun t => L ((M).inner (x (g⁻¹*t)) (y (g⁻¹*t)))) =
      (fun t => L ((M).inner (x t) (y t))) ∘ (fun t => g⁻¹*t) from rfl]
  exact ((measurePreserving_mul_left μ g⁻¹).integral_comp (MeasurableEquiv.mulLeft g⁻¹).measurableEmbedding
    (fun t => L ((M).inner (x t) (y t)))).trans (L.integral_comp_comm (pairing_integrable (M) μ x y))

def actionCLM (g : G) : (P).toModule.V →L[𝕜] (P).toModule.V :=
  (P).extend P (actionRaw E μ g).toLinearMap 1 zero_le_one
    (fun x => by
      change ‖(P).pair (actionRaw E μ g x) (actionRaw E μ g x)‖ ≤ _
      rw [actionRaw_pair,β.norm_apply,one_pow,one_mul])

omit [SecondCountableTopology G] [T2Space G] in
theorem actionCLM_embed (g : G) (x : V) :
    actionCLM E μ g ((P).embed x)=(P).embed (actionRaw E μ g x) :=
  (P).extend_embed P (actionRaw E μ g).toLinearMap 1 zero_le_one _ x

omit [SecondCountableTopology G] [T2Space G] in
theorem actionCLM_one : actionCLM E μ 1=1 := by
  apply (P).ext_embed
  intro x
  rw [actionCLM_embed,actionRaw_one]
  rfl

omit [SecondCountableTopology G] [T2Space G] in
theorem actionCLM_mul (g k : G) : actionCLM E μ (g*k)=actionCLM E μ g*actionCLM E μ k := by
  apply (P).ext_embed
  intro x
  change actionCLM E μ (g*k) ((P).embed x)=actionCLM E μ g (actionCLM E μ k ((P).embed x))
  rw [actionCLM_embed,actionCLM_embed,actionCLM_embed,actionRaw_mul]

omit [SecondCountableTopology G] [T2Space G] in
theorem actionCLM_right (g : G) (x : (P).toModule.V) (b : B) :
    actionCLM E μ g ((P).toModule.right b x)=(P).toModule.right (β g b) (actionCLM E μ g x) := by
  refine isClosed_property (P).denseRange_embed
    (isClosed_eq ((actionCLM E μ g).continuous.comp ((P).toModule.right b).continuous)
      (((P).toModule.right (β g b)).continuous.comp (actionCLM E μ g).continuous)) (fun z => ?_) x
  change actionCLM E μ g ((P).toModule.right b ((P).embed z)) =
    (P).toModule.right (β g b) (actionCLM E μ g ((P).embed z))
  rw [(P).right_embed,actionCLM_embed,actionCLM_embed,(P).right_embed]
  exact congrArg ((P).embed) (actionRaw_right E μ g z b)

omit [SecondCountableTopology G] [T2Space G] in
theorem actionCLM_inner (g : G) (x y : (P).toModule.V) :
    (P).toModule.inner (actionCLM E μ g x) (actionCLM E μ g y)=β g ((P).toModule.inner x y) := by
  refine isClosed_property ((P).denseRange_embed.prodMap (P).denseRange_embed)
    (isClosed_eq ((P).continuous_inner.comp (((actionCLM E μ g).continuous.comp continuous_fst).prodMk
      ((actionCLM E μ g).continuous.comp continuous_snd))) ((β.continuous g).comp (P).continuous_inner))
    (fun z => ?_) (x,y)
  change (P).toModule.inner (actionCLM E μ g ((P).embed z.1)) (actionCLM E μ g ((P).embed z.2)) =
    β g ((P).toModule.inner ((P).embed z.1) ((P).embed z.2))
  rw [actionCLM_embed,actionCLM_embed,(P).inner_embed,(P).inner_embed]
  exact actionRaw_pair E μ g z.1 z.2

omit [SecondCountableTopology G] [T2Space G] in
theorem actionCLM_norm (g : G) (x : (P).toModule.V) : ‖actionCLM E μ g x‖=‖x‖ := by
  have h := congrArg norm (actionCLM_inner E μ g x x)
  rw [(P).toModule.inner_norm,β.norm_apply,(P).toModule.inner_norm] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def action (g : G) : (P).toModule.V ≃ₗᵢ[𝕜] (P).toModule.V where
  toLinearEquiv := { (actionCLM E μ g).toLinearMap with
    invFun := actionCLM E μ g⁻¹
    left_inv x := by
      change (actionCLM E μ g⁻¹ * actionCLM E μ g) x=x
      rw [← actionCLM_mul,inv_mul_cancel,actionCLM_one]; rfl
    right_inv x := by
      change (actionCLM E μ g * actionCLM E μ g⁻¹) x=x
      rw [← actionCLM_mul,mul_inv_cancel,actionCLM_one]; rfl }
  norm_map' := actionCLM_norm E μ g

abbrev equiv : EquivariantHilbertModule β where
  hilbert := (P).toModule
  act := action E μ
  act_one x := congrArg (fun T : (P).toModule.V →L[𝕜] (P).toModule.V => T x) (actionCLM_one E μ)
  act_mul g k x := congrArg (fun T : (P).toModule.V →L[𝕜] (P).toModule.V => T x) (actionCLM_mul E μ g k)
  act_right := actionCLM_right E μ
  act_inner := actionCLM_inner E μ

omit [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [μ.IsMulLeftInvariant] in
theorem embed_norm_le (x : (P).X) : ‖(P).embed x‖ ≤ ‖x‖ := by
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
  rw [(P).norm_embed_sq,← hv,he]
  change ‖∫ t, (M).inner (x t) (x t) ∂μ‖ ≤ ∫ t, ‖x t‖^2 ∂μ
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun t => (M).inner_norm (x t)))

omit [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [μ.IsMulLeftInvariant] in
theorem continuous_embed_raw : Continuous ((P).embed) :=
  (LinearMap.mkContinuous (P).embed 1 (fun x => (embed_norm_le E μ x).trans_eq (one_mul _).symm)).continuous

def pointwiseCoeff (g : G) : V →L[𝕜] V :=
  (E.act g).toLinearIsometry.toContinuousLinearMap.compLpL 2 μ

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [μ.IsMulLeftInvariant] in
theorem pointwiseCoeff_ae (g : G) (x : V) :
    (pointwiseCoeff E μ g x : G → (M).V) =ᵐ[μ] fun t => E.act g (x t) :=
  (E.act g).toLinearIsometry.toContinuousLinearMap.coeFn_compLpL x

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [μ.IsMulLeftInvariant] in
theorem pointwiseCoeff_isometry (g : G) : Isometry (pointwiseCoeff E μ g) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  have h : ∀ᵐ t ∂μ, ‖pointwiseCoeff E μ g x t‖ = ‖x t‖ := by
    filter_upwards [pointwiseCoeff_ae E μ g x] with t ht
    rw [ht,(E.act g).norm_map]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ h=>h.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ h=>h.ge))

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [μ.IsMulLeftInvariant] in
theorem pointwiseCoeff_indicator (g : G) (T : Set G) (hT : MeasurableSet T) (hf : μ T ≠ ∞) (a : (M).V) :
    pointwiseCoeff E μ g (indicatorConstLp 2 hT hf a)=indicatorConstLp 2 hT hf (E.act g a) := by
  apply Lp.ext
  filter_upwards [pointwiseCoeff_ae E μ g (indicatorConstLp 2 hT hf a),
    indicatorConstLp_coeFn (p:=2) (hs:=hT) (hμs:=hf) (c:=a),
    indicatorConstLp_coeFn (p:=2) (hs:=hT) (hμs:=hf) (c:=E.act g a)] with t h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  by_cases ht : t∈T <;> simp [ht]

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [μ.IsMulLeftInvariant] in
theorem continuous_indicator_value (T : Set G) (hT : MeasurableSet T) (hf : μ T ≠ ∞) :
    Continuous (fun a : (M).V => indicatorConstLp 2 hT hf a) := by
  let K : ℝ≥0 := ⟨μ.real T ^ (1/((2:ℝ≥0∞).toReal)),Real.rpow_nonneg ENNReal.toReal_nonneg _⟩
  apply LipschitzWith.continuous (K:=K)
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [dist_eq_norm,dist_eq_norm,indicatorConstLp_sub,norm_indicatorConstLp (by norm_num : (2:ℝ≥0∞)≠0) ENNReal.ofNat_ne_top]
  exact (mul_comm _ _).le

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [μ.IsMulLeftInvariant] in
theorem dense_indicator_span :
    Dense (Submodule.span 𝕜 {x : V | ∃ (T : Set G) (hT : MeasurableSet T) (hf : μ T ≠ ∞) (a : (M).V),
      indicatorConstLp 2 hT hf a=x} : Set V) := by
  let X : Submodule 𝕜 V := Submodule.span 𝕜 {x : V |
    ∃ (T : Set G) (hT : MeasurableSet T) (hf : μ T ≠ ∞) (a : (M).V), indicatorConstLp 2 hT hf a=x}
  intro x
  change x ∈ X.topologicalClosure
  refine Lp.induction ENNReal.ofNat_ne_top (fun v => v ∈ X.topologicalClosure) ?_ ?_
    X.isClosed_topologicalClosure x
  · intro a T hT hf
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact X.le_topologicalClosure (Submodule.subset_span ⟨T,hT,hf.ne,a,rfl⟩)
  · intro a b _ _ _ ha hb
    exact X.topologicalClosure.add_mem ha hb

variable [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SecondCountableTopology G] [T2Space G] in
theorem continuous_shift (x : V) : Continuous fun g : G => shift E μ g x := by
  let F : C(G, C(G, G)) := (⟨fun z : G × G => z.1⁻¹ * z.2, continuous_fst.inv.mul continuous_snd⟩ : C(G × G, G)).curry
  exact continuous_const.compMeasurePreservingLp F.continuous
    (fun g => measurePreserving_mul_left μ g⁻¹) (by norm_num : (2:ℝ≥0∞) ≠ ∞)

omit [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [μ.IsMulLeftInvariant] in
theorem continuous_pointwiseCoeff [E.StronglyContinuous] (x : V) :
    Continuous fun g => pointwiseCoeff E μ g x := by
  apply Universal.continuous_orbits_of_dense_span (pointwiseCoeff E μ) (pointwiseCoeff_isometry E μ)
    (dense_indicator_span E μ) _ x
  rintro _ ⟨T,hT,hf,a,rfl⟩
  exact ((continuous_indicator_value E μ T hT hf).comp (EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E:=E) a)).congr
    (fun g => (pointwiseCoeff_indicator E μ g T hT hf a).symm)

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SecondCountableTopology G] [T2Space G] in
theorem continuous_actionRaw [E.StronglyContinuous] (x : V) : Continuous fun g => actionRaw E μ g x := by
  have h : Continuous fun z : G × V => pointwiseCoeff E μ z.1 z.2 :=
    continuous_prod_of_continuous_lipschitzWith' _ 1 (fun g => (pointwiseCoeff_isometry E μ g).lipschitzWith)
      (continuous_pointwiseCoeff E μ)
  exact h.comp (continuous_id.prodMk (continuous_shift E μ x))

omit [SecondCountableTopology G] [T2Space G] in
theorem continuous_actionCLM [E.StronglyContinuous] (x : (P).toModule.V) :
    Continuous fun g => actionCLM E μ g x := by
  exact continuous_isometric_orbit_of_dense ((P).embed) (continuous_embed_raw E μ)
    (P).denseRange_embed (fun g => actionCLM E μ g) (fun g => (action E μ g).isometry)
    (fun g => actionRaw E μ g) (continuous_actionRaw E μ) (actionCLM_embed E μ) x

instance equivContinuous [E.StronglyContinuous] : (equiv E μ).StronglyContinuous :=
  ⟨continuous_actionCLM E μ⟩

end Bost.Criterion.Universal.L2Module
