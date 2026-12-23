module

public import Bost.Criterion.Haar.CompactGreenJulgTensorInverse
public import Bost.LocallyCompact.HaarReducedFunctoriality
public import Bost.LocallyCompact.KasparovPushCycle
public import Bost.LocallyCompact.KasparovLeftCoefficientFunctor
public import Bost.KK.Descent.Push
public import Bost.KK.Induction
public import Bost.KK.ScalarIndex.Object
public import Mathlib.Analysis.Convex.Integral

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement MeasureTheory MeasureTheory.Measure Filter Set

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]
  (φ : A →⋆ₙₐ[ℂ] B)

local instance greenMapRegularMeasure : μ.Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
local instance greenMapCStarA : Fact (IsCStar ℂ A) := ⟨isCStar_of_nonUnitalCStarAlgebra A⟩
local instance greenMapCStarB : Fact (IsCStar ℂ B) := ⟨isCStar_of_nonUnitalCStarAlgebra B⟩
local notation "M" => greenRegularModule (𝕜 := ℂ) (B := A) μ
local notation "N" => greenRegularModule (𝕜 := ℂ) (B := B) μ
local notation "J₁" => greenContinuousEmbed (𝕜 := ℂ) (B := A) μ
local notation "J₂" => greenContinuousEmbed (𝕜 := ℂ) (B := B) μ

def greenMapCoefficient : A →L[ℂ] B :=
  φ.toNonUnitalAlgHom.toLinearMap.mkContinuous 1 fun a =>
    (NonUnitalStarAlgHom.norm_apply_le φ a).trans_eq (one_mul _).symm

local notation "mapSection" => ContinuousLinearMap.compLeftContinuous ℂ G (greenMapCoefficient φ)

private theorem greenMapSection_inner (a b : C(G,A)) :
    (N).inner (J₂ (mapSection a)) (J₂ (mapSection b)) = φ ((M).inner (J₁ a) (J₁ b)) := by
  rw [greenContinuousEmbed_inner,greenContinuousEmbed_inner]
  let L := (greenMapCoefficient φ).restrictScalars ℝ
  have hi : Integrable (fun t => star (a t) * b t) μ :=
    (a.continuous.star.mul b.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change _ = L (∫ t, star (a t) * b t ∂μ)
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change star (φ (a t)) * φ (b t) = φ (star (a t) * b t)
    rw [map_mul,map_star]

private theorem greenMapSection_norm (a : C(G,A)) : ‖J₂ (mapSection a)‖ ≤ ‖J₁ a‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← (M).inner_norm,← (N).inner_norm,greenMapSection_inner]
  exact NonUnitalStarAlgHom.norm_apply_le φ _

def greenRegularMap : (M).V →L[ℂ] (N).V :=
  ((J₂).comp (mapSection).toLinearMap).extendOfNorm J₁

theorem greenRegularMap_embed (a : C(G,A)) :
    greenRegularMap μ φ (J₁ a) = J₂ (mapSection a) :=
  LinearMap.extendOfNorm_eq (f := (J₂).comp (mapSection).toLinearMap) (e := J₁)
    (greenContinuousEmbed_dense (𝕜 := ℂ) (B := A) μ)
    ⟨1,fun b => (greenMapSection_norm μ φ b).trans_eq (one_mul _).symm⟩ a

theorem greenRegularMap_inner (x y : (M).V) :
    (N).inner (greenRegularMap μ φ x) (greenRegularMap μ φ y)=φ ((M).inner x y) := by
  let L := greenRegularMap μ φ
  have hd := greenContinuousEmbed_dense (𝕜 := ℂ) (B := A) μ
  refine isClosed_property (hd.prodMap hd) (isClosed_eq
    ((N).continuous_pairing.comp ((L.continuous.comp continuous_fst).prodMk (L.continuous.comp continuous_snd)))
    ((greenMapCoefficient φ).continuous.comp (M).continuous_pairing)) (fun p => ?_) (x,y)
  change (N).inner (L (J₁ p.1)) (L (J₁ p.2)) = φ ((M).inner (J₁ p.1) (J₁ p.2))
  dsimp only [L]
  rw [greenRegularMap_embed,greenRegularMap_embed,greenMapSection_inner]

theorem greenRegularMap_right (a : A) (x : (M).V) :
    greenRegularMap μ φ ((M).right a x)=(N).right (φ a) (greenRegularMap μ φ x) := by
  let L := greenRegularMap μ φ
  refine (greenContinuousEmbed_dense (𝕜 := ℂ) (B := A) μ).induction_on x
    (isClosed_eq (L.continuous.comp ((M).right a).continuous)
      (((N).right (φ a)).continuous.comp L.continuous)) fun b => ?_
  change greenRegularMap μ φ ((M).right a (J₁ b))=(N).right (φ a) (greenRegularMap μ φ (J₁ b))
  rw [greenContinuousEmbed_right,greenRegularMap_embed,greenRegularMap_embed,greenContinuousEmbed_right]
  exact congrArg (J₂) (ContinuousMap.ext fun t => map_mul φ (b t) a)

variable {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  [α.StronglyContinuous] [α.PreservesStar] [β.StronglyContinuous] [β.PreservesStar]
  (hφ : ∀ g a, φ (α g a)=β g (φ a))

theorem greenRegularMap_action (g : G) (x : (M).V) :
    greenRegularMap μ φ ((greenRegularEquivariant α μ).act g x) =
      (greenRegularEquivariant β μ).act g (greenRegularMap μ φ x) := by
  let L := greenRegularMap μ φ
  let T₁ := greenRegularActionCLM α μ g
  let T₂ := greenRegularActionCLM β μ g
  change L (T₁ x)=T₂ (L x)
  refine (greenContinuousEmbed_dense (𝕜 := ℂ) (B := A) μ).induction_on x
    (isClosed_eq (L.continuous.comp T₁.continuous) (T₂.continuous.comp L.continuous)) fun b => ?_
  change greenRegularMap μ φ (greenRegularActionCLM α μ g (J₁ b)) =
    greenRegularActionCLM β μ g (greenRegularMap μ φ (J₁ b))
  rw [greenRegularActionCLM_embed,greenRegularMap_embed,greenRegularMap_embed,greenRegularActionCLM_embed]
  exact congrArg (J₂) (ContinuousMap.ext fun t => hφ g (b (t*g)))

private theorem greenMapSection_kernel (f b : C(G,A)) :
    mapSection (greenKernelIntegral (𝕜 := ℂ) μ (greenInvariantKernel α f) b) =
      greenKernelIntegral (𝕜 := ℂ) μ (greenInvariantKernel β (mapSection f)) (mapSection b) := by
  let L := (greenMapCoefficient φ).restrictScalars ℝ
  let K := greenInvariantKernel α f
  ext s
  have hi : Integrable (fun t => K (s,t) * b t) μ :=
    ((K.continuous.comp (continuous_const.prodMk continuous_id)).mul b.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change L (∫ t, K (s,t) * b t ∂μ) = _
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change φ (α s⁻¹ (f (s*t⁻¹)) * b t) = β s⁻¹ (φ (f (s*t⁻¹))) * φ (b t)
    rw [map_mul,hφ]

variable [PartialOrder A] [StarOrderedRing A]

local notation "R₁" => UniversalReducedHaarCrossedProduct α μ
local notation "R₂" => UniversalReducedHaarCrossedProduct β μ
local notation "ρ₁" => faithfulCoefficientRepresentation A
local notation "ρ₂" => faithfulCoefficientRepresentation B
local notation "n₁" => NonUnitalStarAlgHom.toNonUnitalAlgHom ρ₁
local notation "n₂" => NonUnitalStarAlgHom.toNonUnitalAlgHom ρ₂
local notation "h₁" => NonUnitalStarAlgHom.norm_apply_le ρ₁
local notation "h₂" => NonUnitalStarAlgHom.norm_apply_le ρ₂
local notation "s₁" => map_star ρ₁
local notation "s₂" => map_star ρ₂
local notation "i₁" => NonUnitalStarAlgHom.norm_map ρ₁ (faithfulCoefficientRepresentation_injective A)
local notation "i₂" => NonUnitalStarAlgHom.norm_map ρ₂ (faithfulCoefficientRepresentation_injective B)
local notation "O₁" => greenReducedOperatorCLM α μ n₁ h₁ s₁ i₁
local notation "O₂" => greenReducedOperatorCLM β μ n₂ h₂ s₂ i₂
local notation "Λ₂" => greenReducedRepresentation β μ n₂ h₂ s₂ i₂
local notation "C₁" => greenReducedCoefficient α μ n₁ h₁ s₁
local notation "C₂" => greenReducedCoefficient β μ n₂ h₂ s₂
local notation "Φ" => universalReducedHaarMap μ φ hφ

private theorem greenRegularCrossedMap_denseCoeff (f : C(G,A)) : Φ (C₁ f)=C₂ (mapSection f) := by
  change Φ (universalRegularHaarComparison α μ (compactHaarClass α μ f)) =
    universalRegularHaarComparison β μ (compactHaarClass β μ (mapSection f))
  rw [universalReducedHaarMap_apply]
  apply congrArg (universalRegularHaarComparison β μ)
  apply HaarCrossedProduct.ext
  filter_upwards [HaarCrossedProduct.coe_mapCoefficients φ.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom φ) hφ (compactHaarClass α μ f),
    compactHaarClass_ae α μ f,compactHaarClass_ae β μ (mapSection f)] with t h₁' h₂' h₃'
  rw [h₁',h₂',h₃']
  rfl

theorem greenRegularMap_representation (a : ↥R₁) (x : (M).V) :
    greenRegularMap μ φ ((O₁ a).val x)=(O₂ (Φ a)).val (greenRegularMap μ φ x) := by
  let L := greenRegularMap μ φ
  let T₁ := fun p : ↥R₁ × (M).V => (O₁ p.1).val p.2
  let T₂ := fun p : ↥R₁ × (M).V => (O₂ (Φ p.1)).val (L p.2)
  have hT₁ : Continuous T₁ := (continuous_subtype_val.comp ((O₁).continuous.comp continuous_fst)).clm_apply continuous_snd
  have hT₂ : Continuous T₂ := (continuous_subtype_val.comp ((O₂).continuous.comp
    ((continuous_universalReducedHaarMap μ φ hφ).comp continuous_fst))).clm_apply (L.continuous.comp continuous_snd)
  refine isClosed_property ((greenReducedCoefficient_dense α μ n₁ h₁ s₁).prodMap
    (greenContinuousEmbed_dense (𝕜 := ℂ) (B := A) μ)) (isClosed_eq (L.continuous.comp hT₁) hT₂)
    (fun p => ?_) (a,x)
  change L ((O₁ (C₁ p.1)).val (J₁ p.2))=(O₂ (Φ (C₁ p.1))).val (L (J₁ p.2))
  rw [greenRegularCrossedMap_denseCoeff,greenReducedOperatorCLM_apply,greenReducedOperatorCLM_apply]
  change greenRegularMap μ φ (greenKernelOperator μ (greenInvariantKernel α p.1) (J₁ p.2)) =
    greenKernelOperator μ (greenInvariantKernel β (mapSection p.1)) (greenRegularMap μ φ (J₁ p.2))
  rw [greenKernelOperator_embed,greenRegularMap_embed,greenRegularMap_embed,greenKernelOperator_embed,greenMapSection_kernel]

variable [PartialOrder B] [StarOrderedRing B] [TopologicalSpace.SeparableSpace A]
  [TopologicalSpace.SeparableSpace B]

local notation "E₁" => greenRegularEquivariant α μ
local notation "E₂" => greenRegularEquivariant β μ
local notation "γ" => (IsometricAction.trivial : IsometricAction ℂ G ↥R₁)
local instance greenNaturalityReducedA : NonUnitalCStarAlgebra ↥R₁ := universalReducedHaarCStarAlgebra α μ
local instance greenNaturalityReducedB : NonUnitalCStarAlgebra ↥R₂ := universalReducedHaarCStarAlgebra β μ
local instance greenNaturalityModuleReal : NormedSpace ℝ (N).V := NormedSpace.restrictScalars ℝ ℂ _
local instance greenNaturalityModuleTower : IsScalarTower ℝ ℂ (N).V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance greenNaturalityCoeffReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ _
local instance greenNaturalityCoeffTower : IsScalarTower ℝ ℂ B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "L" => greenRegularMap μ φ

private theorem greenMapSection_crossed (b : C(G,A)) : mapSection (greenCrossedVector α b) =
    greenCrossedVector β (mapSection b) := ContinuousMap.ext fun t => hφ t (b t)

private theorem greenRegularMap_tensor (b : C(G,A)) (d : C(G,B)) :
    greenTensorValue β (E₂) μ (L (J₁ b)) d =
      (O₂ (Φ (C₁ (greenCrossedVector α b)))).val (J₂ d) := by
  rw [greenRegularMap_embed,greenRegularCrossedMap_denseCoeff,greenMapSection_crossed]
  exact greenCanonicalCorrespondence_tensor μ (mapSection b) d

private def greenPushSpan : Submodule ℂ (N).V :=
  Submodule.span ℂ (range fun p : (M).V × B => (N).right p.2 (L p.1))

private def greenPullSpan : Submodule ℂ (N).V :=
  Submodule.span ℂ (range fun p : ↥R₁ × (N).V => (O₂ (Φ p.1)).val p.2)

private theorem greenRegular_push_le_pull : greenPushSpan μ φ ≤ (greenPullSpan μ φ hφ).topologicalClosure := by
  let S := (greenPullSpan μ φ hφ).topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,c⟩,rfl⟩
  have hT (d : C(G,B)) : greenTensorValue β (E₂) μ (L x) d ∈ S := by
    let T := (greenTensorValueLeft β (E₂) μ d).comp L
    refine (greenContinuousEmbed_dense (𝕜 := ℂ) (B := A) μ).induction_on x
      (Submodule.isClosed_topologicalClosure _ |>.preimage T.continuous) fun b => ?_
    change greenTensorValue β (E₂) μ (L (J₁ b)) d ∈ S
    rw [greenRegularMap_tensor μ φ hφ]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(_,J₂ d),rfl⟩)
  exact closure_minimal (range_subset_iff.mpr hT) (Submodule.isClosed_topologicalClosure _)
    (greenTensorValue_right_mem_closure β (E₂) μ (L x) c)

private theorem greenRegular_pull_le_push : greenPullSpan μ φ hφ ≤ (greenPushSpan μ φ).topologicalClosure := by
  let S := (greenPushSpan μ φ).topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,y⟩,rfl⟩
  let T := fun p : ↥R₁ × (N).V => (O₂ (Φ p.1)).val p.2
  have hT : Continuous T := (continuous_subtype_val.comp ((O₂).continuous.comp
    ((continuous_universalReducedHaarMap μ φ hφ).comp continuous_fst))).clm_apply continuous_snd
  have hC : DenseRange (fun b : C(G,A) => C₁ (greenCrossedVector α b)) :=
    (greenReducedCoefficient_dense α μ n₁ h₁ s₁).mono (by
      rintro _ ⟨b,rfl⟩
      obtain ⟨d,hd⟩ := (greenCrossedVectorEquiv α).surjective b
      exact ⟨d,congrArg (C₁) hd⟩)
  refine isClosed_property (hC.prodMap (greenContinuousEmbed_dense (𝕜 := ℂ) (B := B) μ))
    (Submodule.isClosed_topologicalClosure _ |>.preimage hT) (fun p => ?_) (a,y)
  change (O₂ (Φ (C₁ (greenCrossedVector α p.1)))).val (J₂ p.2) ∈ S
  rw [← greenRegularMap_tensor μ φ hφ]
  let Sℝ := S.restrictScalars ℝ
  let f := greenTensorSection β (E₂) (L (J₁ p.1)) p.2
  have hi : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ t, f t ∂μ) ∈ Sℝ
  refine Sℝ.convex.integral_mem (Submodule.isClosed_topologicalClosure _) (ae_of_all _ fun t => ?_) hi
  change (N).right (p.2 t) ((E₂).act t⁻¹ (L (J₁ p.1))) ∈ S
  rw [← greenRegularMap_action μ φ hφ]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(_,p.2 t),rfl⟩)

private theorem greenPushSpan_right (b : B) (x : (greenPushSpan μ φ).topologicalClosure) :
    (N).right b x.val ∈ (greenPushSpan μ φ).topologicalClosure := by
  let U := greenPushSpan μ φ
  let S := U.topologicalClosure
  have h : U ≤ S.comap ((N).right b).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨y,d⟩,rfl⟩
    change (N).right b ((N).right d (L y)) ∈ S
    rw [← (N).right_mul]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(y,d*b),rfl⟩)
  exact closure_minimal h (U.isClosed_topologicalClosure.preimage ((N).right b).continuous) x.property

private def greenPushModule : HilbertModule ℂ B :=
  (N).closedModule (greenPushSpan μ φ).topologicalClosure (Submodule.isClosed_topologicalClosure _)
    (greenPushSpan_right μ φ)

private def greenPushModuleGenerator (p : (M).V × B) : (greenPushModule μ φ).V :=
  ⟨(N).right p.2 (L p.1),Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p,rfl⟩)⟩

private theorem greenPushModuleGenerator_dense :
    Dense (Submodule.span ℂ (range (greenPushModuleGenerator μ φ)) : Set (greenPushModule μ φ).V) := by
  let V := (greenPushSpan μ φ).topologicalClosure
  let U := Submodule.span ℂ (range (greenPushModuleGenerator μ φ))
  have hu : U.map V.subtype = greenPushSpan μ φ := by
    rw [Submodule.map_span]
    congr 1
    rw [← range_comp]
    rfl
  intro x
  apply closure_subtype.mpr
  change x.val ∈ closure ((U.map V.subtype : Submodule ℂ (N).V) : Set (N).V)
  rw [hu]
  exact x.property

private def greenPullModuleGenerator (p : ↥R₁ × (N).V) : (greenPushModule μ φ).V :=
  ⟨(O₂ (Φ p.1)).val p.2,greenRegular_pull_le_push μ φ hφ (Submodule.subset_span ⟨p,rfl⟩)⟩

private theorem greenPullModuleGenerator_dense :
    Dense (Submodule.span ℂ (range (greenPullModuleGenerator μ φ hφ)) : Set (greenPushModule μ φ).V) := by
  let V := (greenPushSpan μ φ).topologicalClosure
  let U := Submodule.span ℂ (range (greenPullModuleGenerator μ φ hφ))
  have hu : U.map V.subtype = greenPullSpan μ φ hφ := by
    rw [Submodule.map_span]
    congr 1
    rw [← range_comp]
    rfl
  intro x
  apply closure_subtype.mpr
  change x.val ∈ closure ((U.map V.subtype : Submodule ℂ (N).V) : Set (N).V)
  rw [hu]
  exact closure_minimal (greenRegular_push_le_pull μ φ hφ)
    (Submodule.isClosed_topologicalClosure _) x.property

local notation "P₁" => (greenCanonicalCorrespondence (β := α) μ)
local notation "P₂" => (greenCanonicalCorrespondence (β := β) μ)

variable (z : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ↥(UniversalReducedHaarCrossedProduct α μ)) β)
  (w : KasparovCycle.PushWitness ((greenCanonicalCorrespondence (β := α) μ)).toKasparovCycle φ z.toKasparovCycle)

private theorem greenPushGenerator_inner (p q : (M).V × B) :
    (greenPushModule μ φ).inner (greenPushModuleGenerator μ φ p) (greenPushModuleGenerator μ φ q) =
      z.E.hilbert.inner (w.T p.1 p.2) (w.T q.1 q.2) := by
  change (N).inner ((N).right p.2 (L p.1)) ((N).right q.2 (L q.1)) = _
  rw [(N).inner_right_left,(N).inner_right,greenRegularMap_inner,w.inner]
  rfl

private def greenPushModuleEquiv : z.E.hilbert.V ≃ₗᵢ[ℂ] (greenPushModule μ φ).V :=
  HilbertModule.equivalenceOfSpanningFamily z.E.hilbert (greenPushModule μ φ)
    (fun p : (M).V × B => w.T p.1 p.2) (greenPushModuleGenerator μ φ) w.dense
    (greenPushModuleGenerator_dense μ φ) (greenPushGenerator_inner μ φ z w)

local notation "U" => greenPushModuleEquiv μ φ z w

private theorem greenPushModuleEquiv_apply (x : (M).V) (b : B) :
    (U) (w.T x b) = greenPushModuleGenerator μ φ (x,b) :=
  HilbertModule.equivalenceOfSpanningFamily_apply _ _ _ _ _ _ _ (x,b)

private theorem greenPushModuleEquiv_inner (x y : z.E.hilbert.V) :
    (N).inner ((U) x).val ((U) y).val = z.E.hilbert.inner x y :=
  HilbertModule.equivalenceOfSpanningFamily_inner _ _ _ _ _ _ _ x y

private theorem greenPushModuleEquiv_representation (a : ↥R₁) (x : z.E.hilbert.V) :
    ((U) (z.representation a x)).val=(O₂ (Φ a)).val ((U) x).val := by
  let V := (greenPushSpan μ φ).topologicalClosure
  let j := V.subtypeL.comp (U).toContinuousLinearEquiv.toContinuousLinearMap
  have h : j.comp (z.representation a) = (O₂ (Φ a)).val.comp j := by
    apply ContinuousLinearMap.ext_on (s := range fun p : (M).V × B => w.T p.1 p.2) w.dense
    rintro _ ⟨⟨y,b⟩,rfl⟩
    change ((U) (z.representation a (w.T y b))).val = (O₂ (Φ a)).val ((U) (w.T y b)).val
    rw [w.rep,greenPushModuleEquiv_apply,greenPushModuleEquiv_apply]
    change (N).right b (L ((O₁ a).val y)) = (O₂ (Φ a)).val ((N).right b (L y))
    rw [greenRegularMap_representation μ φ hφ]
    exact ((N).isAdjoint_star (O₂ (Φ a))).rightLinear _ _ |>.symm
  exact DFunLike.congr_fun h x

private theorem greenPushModuleEquiv_action (g : G) (x : z.E.hilbert.V) :
    ((U) (z.E.act g x)).val=(E₂).act g ((U) x).val := by
  let V := (greenPushSpan μ φ).topologicalClosure
  let j := V.subtypeL.comp (U).toContinuousLinearEquiv.toContinuousLinearMap
  have h : j.comp (z.E.act g).toLinearIsometry.toContinuousLinearMap =
      ((E₂).act g).toLinearIsometry.toContinuousLinearMap.comp j := by
    apply ContinuousLinearMap.ext_on (s := range fun p : (M).V × B => w.T p.1 p.2) w.dense
    rintro _ ⟨⟨y,b⟩,rfl⟩
    change ((U) (z.E.act g (w.T y b))).val=(E₂).act g ((U) (w.T y b)).val
    rw [w.act,greenPushModuleEquiv_apply,greenPushModuleEquiv_apply]
    change (N).right (β g b) (L ((E₁).act g y)) = (E₂).act g ((N).right b (L y))
    rw [greenRegularMap_action μ φ hφ,(E₂).act_right]
  exact DFunLike.congr_fun h x

private theorem greenPushModuleEquiv_operator : z.operator=0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext_on (s := range fun p : (M).V × B => w.T p.1 p.2) w.dense
  rintro _ ⟨⟨y,b⟩,rfl⟩
  rw [w.operator]
  change w.T ((0 : (M).V →L[ℂ] (M).V) y) b=0
  simp

private theorem greenPushModuleEquiv_grading : z.grading=1 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext_on (s := range fun p : (M).V × B => w.T p.1 p.2) w.dense
  rintro _ ⟨⟨y,b⟩,rfl⟩
  rw [w.grading]
  rfl

private def greenPullCreation : ↥R₁ →L[ℂ] (N).V →L[ℂ] z.E.hilbert.V :=
  (LinearMap.mk₂ ℂ (fun a y => (U).symm (greenPullModuleGenerator μ φ hφ (a,y)))
    (fun a b y => by
      rw [← map_add]
      apply congrArg (U).symm
      apply Subtype.ext
      change (O₂ (Φ (a+b))).val y = (O₂ (Φ a)).val y+(O₂ (Φ b)).val y
      rw [map_add,map_add]
      rfl)
    (fun r a y => by
      rw [← map_smul]
      apply congrArg (U).symm
      apply Subtype.ext
      change (O₂ (Φ (r • a))).val y = r • (O₂ (Φ a)).val y
      rw [map_smul,map_smul]
      rfl)
    (fun a y t => by
      rw [← map_add]
      apply congrArg (U).symm
      exact Subtype.ext (map_add ((O₂ (Φ a)).val) y t))
    (fun r a y => by
      rw [← map_smul]
      apply congrArg (U).symm
      exact Subtype.ext (map_smul ((O₂ (Φ a)).val) r y))).mkContinuous₂ 1 fun a y => by
        rw [one_mul,(U).symm.norm_map]
        change ‖(O₂ (Φ a)).val y‖ ≤ ‖a‖ * ‖y‖
        exact (((P₂).representation_bound (Φ a)).trans (NonUnitalStarAlgHom.norm_apply_le (Φ) a)) |>
          fun h => ((O₂ (Φ a)).val.le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

local notation "T" => greenPullCreation μ φ hφ z w

private theorem greenPullCreation_apply (a : ↥R₁) (x : (N).V) :
    (U) ((T) a x) = greenPullModuleGenerator μ φ hφ (a,x) :=
  (U).apply_symm_apply _

local instance greenNaturalityTrivial : IsometricAction.StronglyContinuous γ := ⟨fun _ => continuous_const⟩
local instance greenNaturalityTrivialStar : IsometricAction.PreservesStar γ := ⟨fun _ _ => rfl⟩

def greenCanonicalCorrespondencePull : ContinuousKasparovCycle γ β :=
  (P₂).pullbackCoefficients (Φ) (NonUnitalStarAlgHom.norm_apply_le (Φ)) (fun _ _ => rfl)

variable [TopologicalSpace.SeparableSpace ↥(UniversalReducedHaarCrossedProduct α μ)]

abbrev greenRegularUnit : KasparovCycle γ γ :=
  selfHomomorphismCycle γ (NonUnitalStarAlgHom.id ℂ ↥R₁) (fun _ => le_rfl) (fun _ _ => rfl)
    (KK.RealCStar.mem_closure_span_mul_star_rclike (isCStar_of_nonUnitalCStarAlgebra ↥R₁))

theorem greenRegularPullProduct :
    KasparovCycle.IsKasparovProduct (greenRegularUnit (α := α) μ)
      (greenCanonicalCorrespondencePull μ φ hφ).toKasparovCycle z.toKasparovCycle := by
  let D := greenCanonicalCorrespondencePull μ φ hφ
  have hz := greenPushModuleEquiv_operator μ φ z w
  refine ⟨star_zero _,star_zero _,?_,T,?_,?_,?_,?_,?_,?_,0,?_,?_⟩
  · rw [hz,star_zero]
  · intro a b x y
    change ↥R₁ at a b
    rw [← greenPushModuleEquiv_inner μ φ z w,greenPullCreation_apply,greenPullCreation_apply]
    change (N).inner ((Λ₂ (Φ a)).val x) ((Λ₂ (Φ b)).val y)=(N).inner x ((Λ₂ (Φ (star a*b))).val y)
    have h : star (Λ₂ (Φ a)) * Λ₂ (Φ b) = Λ₂ (Φ (star a*b)) := by
      simp only [map_mul,map_star]
    exact ((N).isAdjoint_star (Λ₂ (Φ a)) x ((Λ₂ (Φ b)).val y)).trans
      (congrArg (fun R : (N).adjointable => (N).inner x (R.val y)) h)
  · have hd := (U).symm.surjective.denseRange.dense_image (U).symm.continuous
      (greenPullModuleGenerator_dense μ φ hφ)
    refine hd.mono ?_
    rintro _ ⟨x,hx,rfl⟩
    change (U).symm x ∈ Submodule.span ℂ (range fun p : ↥R₁ × (N).V => (T) p.1 p.2)
    have hsub : Submodule.span ℂ (range (greenPullModuleGenerator μ φ hφ)) ≤
        (Submodule.span ℂ (range fun p : ↥R₁ × (N).V => (T) p.1 p.2)).comap (U).symm.toLinearEquiv.toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨p,rfl⟩; exact Submodule.subset_span ⟨p,rfl⟩)
    exact hsub hx
  · intro a b x
    change z.representation a ((T) b x)=(T) (a*b) x
    apply (U).injective
    apply Subtype.ext
    rw [greenPushModuleEquiv_representation μ φ hφ z w,greenPullCreation_apply,greenPullCreation_apply]
    change (Λ₂ (Φ a)).val ((Λ₂ (Φ b)).val x)=(Λ₂ (Φ (a*b))).val x
    rw [map_mul,map_mul]
    rfl
  · intro a x
    rw [greenPushModuleEquiv_grading μ φ z w]
    rfl
  · intro g a x
    change z.E.act g ((T) a x)=(T) a ((E₂).act g x)
    apply (U).injective
    apply Subtype.ext
    rw [greenPushModuleEquiv_action μ φ hφ z w,greenPullCreation_apply,greenPullCreation_apply]
    exact DFunLike.congr_fun (greenReducedRepresentation_commutes β μ n₂ h₂ s₂ i₂ g (Φ a)) x
  · intro a
    change ((T) a).comp (0 : (N).V →L[ℂ] (N).V) -z.operator.val.comp ((T) a) ∈ _
    rw [hz]
    exact (by simpa only [ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp,sub_self] using
      ((N).mixedCompactOperators z.E.hilbert).zero_mem)
  · intro a x
    change (0 : z.E.hilbert.V) = (T) 0 x
    rw [map_zero]
    rfl
  · intro a
    refine ⟨0,Submodule.zero_mem _,fun y => ⟨0,?_⟩⟩
    simp only [hz,zero_mul,mul_zero,add_zero,star_zero]
    exact z.E.hilbert.inner_zero_right y

end Bost.Criterion.Haar

namespace Bost.Criterion.Haar

open CategoryTheory Analytic LocallyCompact Statement KK MeasureTheory MeasureTheory.Measure TopologicalSpace

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]

local instance greenReducedObjRegular : μ.Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
local instance greenReducedObjOrder (X : Obj.{max u v} ℂ G) : PartialOrder X.alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance greenReducedObjStarOrder (X : Obj.{max u v} ℂ G) : StarOrderedRing X.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

abbrev greenReducedCarrier (X : Obj.{max u v} ℂ G) := ↥(UniversalReducedHaarCrossedProduct X.alg.action μ)

local instance greenReducedObjCStar (X : Obj.{max u v} ℂ G) : NonUnitalCStarAlgebra (greenReducedCarrier μ X) :=
  universalReducedHaarCStarAlgebra X.alg.action μ

local instance greenReducedObjSeparable (X : Obj.{max u v} ℂ G) : SeparableSpace (greenReducedCarrier μ X) := by
  let : SecondCountableTopology X.alg.carrier := UniformSpace.secondCountable_of_separable _
  let α := X.alg.action
  let f := fun b : C(G,X.alg.carrier) => universalRegularHaarComparison α μ (compactHaarClass α μ b)
  have hd : DenseRange (compactHaarClass α μ) :=
    ContinuousMap.toLp_denseRange (p := 1) X.alg.carrier μ ℂ (by norm_num)
  have hc : Continuous (universalRegularHaarComparison α μ) :=
    AddMonoidHomClass.continuous_of_bound _ 1 (fun b => (norm_universalRegularHaarComparison_le α μ b).trans_eq (one_mul _).symm)
  exact ((denseRange_universalRegularHaarComparison α μ).comp hd hc).separableSpace
    (hc.comp (ContinuousMap.toLp 1 μ ℂ).continuous)

local instance greenReducedObjFact (X : Obj.{max u v} ℂ G) : Fact (IsCStar ℂ (greenReducedCarrier μ X)) :=
  ⟨isCStar_of_nonUnitalCStarAlgebra _⟩

abbrev greenReducedObj (H : Type w) [Group H] [TopologicalSpace H] (X : Obj.{max u v} ℂ G) :
    Obj.{max u v} ℂ H := ScalarIndex.trivialCoeffObj (greenReducedCarrier μ X)

def greenReducedHom (H : Type w) [Group H] [TopologicalSpace H]
    {X Y : Obj.{max u v} ℂ G} (f : EquivHom X Y) : EquivHom (greenReducedObj μ H X) (greenReducedObj μ H Y) where
  toHom := universalReducedHaarMap μ f.toHom f.equivariant
  equivariant _ _ := rfl

abbrev greenCanonicalClass (X : Obj.{max u v} ℂ G) : greenReducedObj μ G X ⟶ X :=
  cls (X := greenReducedObj μ G X) (Y := X) (greenCanonicalCorrespondence μ)

theorem greenCanonicalClass_natural {X Y : Obj.{max u v} ℂ G} (f : EquivHom X Y) :
    ofHom (greenReducedHom μ G f) ≫ greenCanonicalClass μ Y = greenCanonicalClass μ X ≫ ofHom f := by
  let Xr := greenReducedObj μ G X
  let Yr := greenReducedObj μ G Y
  let C₁ : Xr.Cycle X := greenCanonicalCorrespondence μ
  let C₂ : Yr.Cycle Y := greenCanonicalCorrespondence μ
  let fr := greenReducedHom μ G f
  have hC₂ : Essential C₂ := greenCanonicalCorrespondence_essential μ
  rw [show ofHom fr ≫ cls C₂ = cls (C₂.homPullback fr.toHom fr.norm_le fr.equivariant) from
    ofHom_comp_cls_pullback fr C₂ (star_zero _) hC₂]
  obtain ⟨z,hz,⟨W⟩⟩ := exists_push C₁ (star_zero _) f
  rw [← show cls z = greenCanonicalClass μ X ≫ ofHom f from hz]
  let D : Xr.Cycle Y := greenCanonicalCorrespondencePull μ f.toHom f.equivariant
  have hP := greenRegularPullProduct μ f.toHom f.equivariant z W
  have hp : (𝟙 Xr) ≫ cls D = cls z := by
    rw [← ofHom_id,ofHom_eq_cls_selfHomCycle]
    exact comp_eq_of_isKasparovProduct _ _ _ hP
  rw [Category.id_comp] at hp
  exact hp

end Bost.Criterion.Haar
