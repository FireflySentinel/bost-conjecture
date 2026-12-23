module

public import Bost.Criterion.Haar.CompactGreenJulgCovariance

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement MeasureTheory MeasureTheory.Measure Filter

variable {𝕜 : Type} {A G : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [StarRing A] [CStarRing A]
  [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] [α.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.WeaklyRegular]

local notation "M" => greenRegularModule (𝕜 := 𝕜) (B := A) μ
local notation "J" => greenContinuousEmbed (𝕜 := 𝕜) (B := A) μ

local instance greenActionReal : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
local instance greenActionTower : IsScalarTower ℝ 𝕜 A := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

def greenRightTranslateLinear (g : G) : C(G,A) →ₗ[𝕜] C(G,A) where
  toFun := greenRegularRightTranslate α g
  map_add' b d := ContinuousMap.ext fun t => map_add (α g) (b (t*g)) (d (t*g))
  map_smul' r b := ContinuousMap.ext fun t => α.map_smul g r (b (t*g))

omit [α.StronglyContinuous] [μ.WeaklyRegular] in
theorem greenEmbed_rightTranslate_inner (g : G) (b d : C(G,A)) :
    (M).inner (J (greenRegularRightTranslate α g b)) (J (greenRegularRightTranslate α g d)) =
      α g ((M).inner (J b) (J d)) := by
  let : IsMulRightInvariant μ := compactHaarProbability_isMulRightInvariant μ
  rw [greenContinuousEmbed_inner,greenContinuousEmbed_inner]
  let L := (α.toContinuousLinearMap g).restrictScalars ℝ
  let f := fun t => star (b t) * d t
  have hf : Integrable f μ := (b.continuous.star.mul d.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ t, L (f (t*g)) ∂μ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro t
      change star (α g (b (t*g))) * α g (d (t*g)) = α g (star (b (t*g)) * d (t*g))
      rw [map_mul (α g),IsometricAction.PreservesStar.map_star]
    _ = ∫ t, L (f t) ∂μ := integral_mul_right_eq_self (μ := μ) (fun t => L (f t)) g
    _ = _ := L.integral_comp_comm hf

omit [α.StronglyContinuous] [μ.WeaklyRegular] in
theorem greenEmbed_rightTranslate_norm (g : G) (b : C(G,A)) : ‖J (greenRegularRightTranslate α g b)‖ = ‖J b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (M).inner_norm, ← (M).inner_norm,greenEmbed_rightTranslate_inner,α.norm_apply]

def greenRegularActionCLM (g : G) : (M).V →L[𝕜] (M).V :=
  ((J).comp (greenRightTranslateLinear α g)).extendOfNorm (J)

omit [α.StronglyContinuous] in
theorem greenRegularActionCLM_embed (g : G) (b : C(G,A)) :
    greenRegularActionCLM α μ g (J b) = J (greenRegularRightTranslate α g b) := by
  have h : ∃ c : ℝ, ∀ d : C(G,A), ‖(J).comp (greenRightTranslateLinear α g) d‖ ≤ c * ‖J d‖ :=
    ⟨1,fun d => by rw [one_mul]; exact (greenEmbed_rightTranslate_norm α μ g d).le⟩
  exact LinearMap.extendOfNorm_eq (f := (J).comp (greenRightTranslateLinear α g)) (e := J)
    (greenContinuousEmbed_dense (𝕜 := 𝕜) μ) h b

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [StarRing A] [CStarRing A]
  [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [α.StronglyContinuous] [α.PreservesStar] in
theorem greenRightTranslate_one (b : C(G,A)) : greenRegularRightTranslate α 1 b = b :=
  ContinuousMap.ext fun t => by change α 1 (b (t*1)) = b t; rw [mul_one,α.one_apply]

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [StarRing A] [CStarRing A]
  [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [α.StronglyContinuous] [α.PreservesStar] in
theorem greenRightTranslate_mul (g h : G) (b : C(G,A)) :
    greenRegularRightTranslate α (g*h) b = greenRegularRightTranslate α g (greenRegularRightTranslate α h b) :=
  ContinuousMap.ext fun t => by
    change α (g*h) (b (t*(g*h))) = α g (α h (b ((t*g)*h)))
    rw [α.mul_apply,mul_assoc]

omit [α.StronglyContinuous] in
theorem greenRegularActionCLM_one : greenRegularActionCLM α μ 1 = 1 := by
  apply ContinuousLinearMap.ext
  refine isClosed_property (greenContinuousEmbed_dense (𝕜 := 𝕜) (B := A) μ)
    (isClosed_eq (greenRegularActionCLM α μ 1).continuous continuous_id) fun b => ?_
  change greenRegularActionCLM α μ 1 (J b) = J b
  rw [greenRegularActionCLM_embed,greenRightTranslate_one]

omit [α.StronglyContinuous] in
theorem greenRegularActionCLM_mul (g h : G) :
    greenRegularActionCLM α μ (g*h) = greenRegularActionCLM α μ g * greenRegularActionCLM α μ h := by
  apply ContinuousLinearMap.ext
  refine isClosed_property (greenContinuousEmbed_dense (𝕜 := 𝕜) (B := A) μ)
    (isClosed_eq (greenRegularActionCLM α μ (g*h)).continuous
      ((greenRegularActionCLM α μ g).continuous.comp (greenRegularActionCLM α μ h).continuous)) fun b => ?_
  change greenRegularActionCLM α μ (g*h) (J b) = greenRegularActionCLM α μ g (greenRegularActionCLM α μ h (J b))
  rw [greenRegularActionCLM_embed,greenRegularActionCLM_embed,greenRegularActionCLM_embed,greenRightTranslate_mul]

omit [α.StronglyContinuous] in
theorem greenRegularActionCLM_norm (g : G) (x : (M).V) : ‖greenRegularActionCLM α μ g x‖ = ‖x‖ := by
  refine isClosed_property (greenContinuousEmbed_dense (𝕜 := 𝕜) (B := A) μ)
    (isClosed_eq (greenRegularActionCLM α μ g).continuous.norm continuous_norm) (fun b => ?_) x
  rw [greenRegularActionCLM_embed]
  exact greenEmbed_rightTranslate_norm α μ g b

omit [α.StronglyContinuous] in
theorem greenRegularActionCLM_inner (g : G) (x y : (M).V) :
    (M).inner (greenRegularActionCLM α μ g x) (greenRegularActionCLM α μ g y) = α g ((M).inner x y) := by
  let T := greenRegularActionCLM α μ g
  let h := greenContinuousEmbed_dense (𝕜 := 𝕜) (B := A) μ
  refine isClosed_property (h.prodMap h) (isClosed_eq
    ((M).continuous_pairing.comp ((T.continuous.comp continuous_fst).prodMk (T.continuous.comp continuous_snd)))
    ((α.continuous g).comp (M).continuous_pairing)) (fun b => ?_) (x,y)
  change (M).inner (T (J b.1)) (T (J b.2)) = α g ((M).inner (J b.1) (J b.2))
  dsimp only [T]
  rw [greenRegularActionCLM_embed,greenRegularActionCLM_embed,greenEmbed_rightTranslate_inner]

omit [α.StronglyContinuous] in
theorem greenRegularActionCLM_right (g : G) (x : (M).V) (a : A) :
    greenRegularActionCLM α μ g ((M).right a x) = (M).right (α g a) (greenRegularActionCLM α μ g x) := by
  let T := greenRegularActionCLM α μ g
  refine isClosed_property (greenContinuousEmbed_dense (𝕜 := 𝕜) (B := A) μ)
    (isClosed_eq (T.continuous.comp ((M).right a).continuous) (((M).right (α g a)).continuous.comp T.continuous))
    (fun b => ?_) x
  change T ((M).right a (J b)) = (M).right (α g a) (T (J b))
  dsimp only [T]
  rw [greenContinuousEmbed_right,greenRegularActionCLM_embed,greenRegularActionCLM_embed,greenContinuousEmbed_right]
  apply congrArg (J)
  apply ContinuousMap.ext
  intro t
  change α g (b (t*g)*a) = α g (b (t*g))*α g a
  exact map_mul _ _ _

def greenRegularActionIso (g : G) : (M).V ≃ₗᵢ[𝕜] (M).V where
  toLinearEquiv :=
    { (greenRegularActionCLM α μ g).toLinearMap with
      invFun := greenRegularActionCLM α μ g⁻¹
      left_inv := fun x => by
        change (greenRegularActionCLM α μ g⁻¹ * greenRegularActionCLM α μ g) x = x
        rw [← greenRegularActionCLM_mul,inv_mul_cancel,greenRegularActionCLM_one]
        rfl
      right_inv := fun x => by
        change (greenRegularActionCLM α μ g * greenRegularActionCLM α μ g⁻¹) x = x
        rw [← greenRegularActionCLM_mul,mul_inv_cancel,greenRegularActionCLM_one]
        rfl }
  norm_map' := greenRegularActionCLM_norm α μ g

def greenRegularEquivariant : EquivariantHilbertModule α where
  hilbert := M
  act := greenRegularActionIso α μ
  act_one x := DFunLike.congr_fun (greenRegularActionCLM_one α μ) x
  act_mul g h x := DFunLike.congr_fun (greenRegularActionCLM_mul α μ g h) x
  act_right := greenRegularActionCLM_right α μ
  act_inner := greenRegularActionCLM_inner α μ

omit [α.StronglyContinuous] in
theorem greenRegularActionCLM_isometry (g : G) : Isometry (greenRegularActionCLM α μ g) :=
  (greenRegularActionIso α μ g).isometry

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [StarRing A] [CStarRing A]
  [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [α.PreservesStar] in
theorem greenRightTranslate_continuous (b : C(G,A)) : Continuous (fun g : G => greenRegularRightTranslate α g b) := by
  let F : C(G × G,A) :=
    ⟨fun z => α z.1 (b (z.2*z.1)), α.continuous_uncurry.comp
      (continuous_fst.prodMk (b.continuous.comp (continuous_snd.mul continuous_fst)))⟩
  exact F.curry.continuous

private theorem continuous_left_slice {P Q R : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace R] {f : P × Q → R} (h : Continuous f) (q : Q) :
    Continuous fun p : P => f (p,q) := h.comp (continuous_id.prodMk continuous_const)

theorem greenRegularActionCLM_continuous (x : (M).V) :
    Continuous (fun g : G => greenRegularActionCLM α μ g x) := by
  let j := (J).mkContinuous 1 (fun b => by rw [one_mul]; exact greenContinuousEmbed_norm_le μ b)
  have h : Continuous (fun p : G × (M).V => greenRegularActionCLM α μ p.1 p.2) :=
    continuous_prod_of_dense_continuous_lipschitzWith'
      (fun p : G × (M).V => greenRegularActionCLM α μ p.1 p.2) 1
      (greenContinuousEmbed_dense (𝕜 := 𝕜) (B := A) μ)
      (fun g => (greenRegularActionCLM_isometry α μ g).lipschitzWith) (by
        rintro _ ⟨b,rfl⟩
        exact (j.continuous.comp (greenRightTranslate_continuous α b)).congr
          (fun g => (greenRegularActionCLM_embed α μ g b).symm))
  exact continuous_left_slice (f := fun p : G × (M).V => greenRegularActionCLM α μ p.1 p.2) h x

instance greenRegularEquivariant_stronglyContinuous : (greenRegularEquivariant α μ).StronglyContinuous where
  continuous_orbit := greenRegularActionCLM_continuous α μ

theorem greenRegularActionCLM_covariant (f : C(G,A)) (g : G) :
    (greenRegularActionCLM α μ g).comp (greenKernelOperator μ (greenInvariantKernel α f)) =
      (greenKernelOperator μ (greenInvariantKernel α f)).comp (greenRegularActionCLM α μ g) := by
  let T := greenRegularActionCLM α μ g
  let Q := greenKernelOperator (𝕜 := 𝕜) μ (greenInvariantKernel α f)
  apply ContinuousLinearMap.ext
  refine isClosed_property (greenContinuousEmbed_dense (𝕜 := 𝕜) (B := A) μ)
    (isClosed_eq (T.continuous.comp Q.continuous) (Q.continuous.comp T.continuous)) fun b => ?_
  change T (Q (J b)) = Q (T (J b))
  dsimp only [T,Q]
  rw [greenKernelOperator_embed,greenRegularActionCLM_embed,greenRegularActionCLM_embed,
    greenKernelOperator_embed,greenKernelIntegral_covariant]

end Bost.Criterion.Haar
