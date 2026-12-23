module

public import Bost.Criterion.Haar.CompactGreenJulgReduced
public import Bost.LocallyCompact.ReducedCrossedProduct

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement MeasureTheory MeasureTheory.Measure Filter Set

variable {𝕜 : Type} {A G : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [StarRing A] [CStarRing A]
  [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] [α.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.WeaklyRegular] [μ.InnerRegular]

local instance greenRepReal : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
local instance greenRepTower : IsScalarTower ℝ 𝕜 A := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance greenRepMulTower : IsScalarTower ℝ A A := ⟨fun r b d => smul_mul_assoc (r : 𝕜) b d⟩
local instance greenRepSmulComm : SMulCommClass ℝ A A := ⟨fun r b d => smul_comm (r : 𝕜) b d⟩
local instance greenRepStarReal : StarModule ℝ A := ⟨fun r b => by
  change star ((r : 𝕜) • b) = (r : 𝕜) • star b
  rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]⟩

local notation "M" => greenRegularModule (𝕜 := 𝕜) (B := A) μ
local notation "J" => greenContinuousEmbed (𝕜 := 𝕜) (B := A) μ
local notation "T" => greenKernelOperator (𝕜 := 𝕜) μ
local notation "L" => greenKernelOperatorLinear (𝕜 := 𝕜) (B := A) μ

local instance greenCoeffAdd : AddCommMonoid C(G,A) :=
  (inferInstance : NormedAddCommGroup C(G,A)).toAddCommMonoid
local instance greenCoeffModule : Module 𝕜 C(G,A) :=
  (inferInstance : NormedSpace 𝕜 C(G,A)).toModule
local instance greenAdjointableNormedAdd : NormedAddCommGroup (M).adjointable :=
  (M).adjointableNormedAddCommGroup
local instance greenAdjointableAdd : AddCommMonoid (M).adjointable :=
  (greenAdjointableNormedAdd (𝕜 := 𝕜) (A := A) (μ := μ)).toAddCommMonoid
local instance greenAdjointableSpace : NormedSpace 𝕜 (M).adjointable :=
  (M).adjointableNormedSpace
local instance greenAdjointableModule : Module 𝕜 (M).adjointable :=
  (greenAdjointableSpace (𝕜 := 𝕜) (A := A) (μ := μ)).toModule
local instance greenAdjointableNormedRing : NonUnitalNormedRing (M).adjointable :=
  @NormedRing.toNonUnitalNormedRing _ (M).adjointableNormedRing

def greenCoeffStar (f : C(G,A)) : C(G,A) :=
  ⟨fun g => α g (star (f g⁻¹)), α.continuous_uncurry.comp
    (continuous_id.prodMk (f.continuous.comp continuous_inv).star)⟩

include μ in
omit [μ.WeaklyRegular] in
private theorem greenModularOne (g : G) : modularCharacter g = 1 := by
  let : IsMulRightInvariant μ := compactHaarProbability_isMulRightInvariant μ
  have h := congrArg (fun ν : Measure G => ν (Set.univ : Set G))
    (map_right_mul_eq_modularCharacterFun_smul μ g)
  rw [map_mul_right_eq_self] at h
  change modularCharacterFun g = 1
  exact ENNReal.coe_eq_one.mp (by simpa only [measure_univ,Measure.coe_nnreal_smul_apply,mul_one] using h.symm)

omit [Fact (IsCStar 𝕜 A)] [μ.WeaklyRegular] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [CompleteSpace A] [StarModule 𝕜 A] [α.PreservesStar] in
theorem greenCoeffStar_class (f : C(G,A)) : compactHaarClass α μ (greenCoeffStar α f) =
    star (compactHaarClass α μ f) := by
  apply HaarCrossedProduct.ext
  refine (compactHaarClass_ae α μ _).trans ?_
  refine EventuallyEq.trans ?_ ((HaarCrossedProduct.coe_star α μ _).trans (starRepresentative_congr α μ
    (compactHaarClass_ae α μ f))).symm
  exact ae_of_all μ fun g => by
    change α g (star (f g⁻¹)) = (modularCharacter g : ℝ) • α g (star (f g⁻¹))
    rw [greenModularOne μ,NNReal.coe_one,one_smul]

def greenCoeffOperator (f : C(G,A)) : (M).adjointable := greenKernelAdjointable μ (greenInvariantKernel α f)

def greenCoeffOperatorLinear : C(G,A) →ₗ[𝕜] (M).adjointable where
  toFun := greenCoeffOperator α μ
  map_add' f b := by
    apply Subtype.ext
    change L (greenInvariantKernel α (f+b)) = L (greenInvariantKernel α f) + L (greenInvariantKernel α b)
    have h : greenInvariantKernel α (f+b) = greenInvariantKernel α f + greenInvariantKernel α b :=
      ContinuousMap.ext fun t => map_add (α t.1⁻¹) _ _
    rw [h,map_add]
  map_smul' r f := by
    apply Subtype.ext
    change L (greenInvariantKernel α (r • f)) = r • L (greenInvariantKernel α f)
    have h : greenInvariantKernel α (r • f) = r • greenInvariantKernel α f :=
      ContinuousMap.ext fun t => α.map_smul t.1⁻¹ r _
    rw [h,map_smul]

omit [μ.IsHaarMeasure] [μ.InnerRegular] in
theorem greenCoeffOperator_star (f : C(G,A)) : greenCoeffOperator α μ (greenCoeffStar α f) =
    star (greenCoeffOperator α μ f) := by
  apply Subtype.ext
  have h : greenInvariantKernel α (greenCoeffStar α f) = greenKernelStar (greenInvariantKernel α f) := by
    apply ContinuousMap.ext
    rintro ⟨s,t⟩
    change α s⁻¹ (α (s*t⁻¹) (star (f ((s*t⁻¹)⁻¹)))) = star (greenInvariantKernel α f (t,s))
    rw [mul_inv_rev,inv_inv]
    exact greenKernel_adjoint α f s t
  change (T) (greenInvariantKernel α (greenCoeffStar α f)) = (star (greenCoeffOperator α μ f)).val
  rw [h]
  exact (greenKernelOperator_isAdjoint μ (greenInvariantKernel α f)).unique
    ((M).isAdjoint_star (greenCoeffOperator α μ f))

omit [StarRing A] [CStarRing A] [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)] [T2Space G]
  [α.PreservesStar] [μ.WeaklyRegular] [μ.InnerRegular] [IsScalarTower 𝕜 A A]
  [SMulCommClass 𝕜 A A] [CompleteSpace A] [IsTopologicalGroup G] [α.StronglyContinuous] in
private theorem greenCompactHaarClass_injective : Function.Injective (compactHaarClass α μ) := by
  intro f b h
  apply ContinuousMap.ext
  have hf := (compactHaarClass_ae α μ f).symm
  rw [h] at hf
  have h' := hf.trans (compactHaarClass_ae α μ b)
  exact congrFun (Measure.eq_of_ae_eq h' f.continuous b.continuous)

omit [α.PreservesStar] [μ.InnerRegular] in
theorem greenCoeffOperator_mul (f b : C(G,A)) :
    greenCoeffOperator α μ (compactHaarConvolution α μ f b) = greenCoeffOperator α μ f * greenCoeffOperator α μ b := by
  apply Subtype.ext
  let S := (T) (greenInvariantKernel α (compactHaarConvolution α μ f b))
  let P := (T) (greenInvariantKernel α f)
  let Q := (T) (greenInvariantKernel α b)
  change S = P.comp Q
  apply ContinuousLinearMap.ext
  refine isClosed_property (greenContinuousEmbed_dense (𝕜 := 𝕜) (B := A) μ)
    (isClosed_eq S.continuous (P.continuous.comp Q.continuous)) fun d => ?_
  change S (J d) = P (Q (J d))
  dsimp only [S,P,Q]
  rw [greenKernelOperator_embed,greenKernelOperator_embed,greenKernelOperator_embed]
  apply congrArg (J)
  apply (greenCrossedVectorEquiv α).injective
  change greenCrossedVector α _ = greenCrossedVector α _
  rw [greenKernelIntegral_crossed,greenKernelIntegral_crossed,greenKernelIntegral_crossed]
  apply greenCompactHaarClass_injective α μ
  simp only [compactHaarClass_mul,mul_assoc]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
  (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
  (hstar : ∀ a, ρ (star a) = star (ρ a)) (hiso : ∀ a, ‖ρ a‖ = ‖a‖)

local notation "R" => reducedHaarStarSubalgebra α μ ρ hρ hstar
local notation "V" => HaarL2 (H := H) μ

local instance greenReducedRing : NonUnitalNormedRing ↥R :=
  NonUnitalSubalgebra.nonUnitalNormedRing (R).toNonUnitalSubalgebra
local instance greenReducedNormedAdd : NormedAddCommGroup ↥R :=
  (greenReducedRing (μ := μ) (α := α) (ρ := ρ) (hρ := hρ) (hstar := hstar)).toNormedAddCommGroup
local instance greenReducedAdd : AddCommMonoid ↥R :=
  (greenReducedNormedAdd (μ := μ) (α := α) (ρ := ρ) (hρ := hρ) (hstar := hstar)).toAddCommMonoid
local instance greenReducedSpace : NormedSpace 𝕜 ↥R :=
  Submodule.normedSpace (R).toNonUnitalSubalgebra.toSubmodule
local instance greenReducedModule : Module 𝕜 ↥R :=
  (greenReducedSpace (μ := μ) (α := α) (ρ := ρ) (hρ := hρ) (hstar := hstar)).toModule

local instance greenReducedContinuousStar : ContinuousStar ↥R := by
  have h : Continuous fun f : V →L[𝕜] V => ContinuousLinearMap.adjoint f :=
    ContinuousLinearMap.adjoint.continuous
  exact ⟨(h.comp (continuous_subtype_val : Continuous fun a : ↥R => a.val)).subtype_mk
    (fun a => (R).star_mem' a.property)⟩

local instance greenAdjointableContinuousStar : ContinuousStar (M).adjointable := by
  refine ⟨(show Isometry (star : (M).adjointable → (M).adjointable) by
    apply Isometry.of_dist_eq
    intro a b
    rw [dist_eq_norm,dist_eq_norm,← star_sub,norm_star]).continuous⟩

def greenReducedCoefficient : C(G,A) →ₗ[𝕜] ↥R where
  toFun f := regularHaarStarComparison α μ ρ hρ hstar (compactHaarClass α μ f)
  map_add' f g := by
    let q := regularHaarStarComparison α μ ρ hρ hstar
    have h : compactHaarClass α μ (f+g) = compactHaarClass α μ f + compactHaarClass α μ g :=
      map_add (ContinuousMap.toLp 1 μ 𝕜) f g
    exact (congrArg q h).trans (map_add q _ _)
  map_smul' r f := by
    let q := regularHaarStarComparison α μ ρ hρ hstar
    have h : compactHaarClass α μ (r • f) = r • compactHaarClass α μ f :=
      map_smul (ContinuousMap.toLp 1 μ 𝕜) r f
    exact (congrArg q h).trans (q.toNonUnitalAlgHom.map_smul' r (compactHaarClass α μ f))

omit [Fact (IsCStar 𝕜 A)] [StarModule 𝕜 A] in
theorem greenReducedCoefficient_dense : DenseRange (greenReducedCoefficient α μ ρ hρ hstar) := by
  let f := regularHaarStarComparison α μ ρ hρ hstar
  have hc : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun a => by
    rw [one_mul]
    exact norm_regularHaarStarComparison_le α μ ρ hρ hstar a
  exact (denseRange_regularHaarStarComparison α μ ρ hρ hstar).comp
    (ContinuousMap.toLp_denseRange (p := 1) A μ 𝕜 (by norm_num)) hc

include hiso in
theorem greenReducedCoefficient_bound (f : C(G,A)) :
    ‖greenCoeffOperator α μ f‖ ≤ ‖greenReducedCoefficient α μ ρ hρ hstar f‖ :=
  greenRegular_norm_le α μ ρ hρ hstar hiso f

structure GreenLinearExtension {P B D : Type*} [normedB : NormedAddCommGroup B]
    [normedD : NormedAddCommGroup D] [spaceB : NormedSpace 𝕜 B] [spaceD : NormedSpace 𝕜 D]
    (e : P → B) (f : P → D) where
  map : B →L[𝕜] D
  agrees : ∀ x, map (e x) = f x
  bound : ∀ x, ‖map x‖ ≤ ‖x‖

def greenLinearExtension {P B D : Type*} [NormedAddCommGroup P] [normedB : NormedAddCommGroup B]
    [normedD : NormedAddCommGroup D] [NormedSpace 𝕜 P] [spaceB : NormedSpace 𝕜 B] [spaceD : NormedSpace 𝕜 D]
    [CompleteSpace D] (e : P →ₗ[𝕜] B) (f : P →ₗ[𝕜] D) (he : DenseRange e)
    (hf : ∀ a, ‖f a‖ ≤ ‖e a‖) : GreenLinearExtension (𝕜 := 𝕜) e f where
  map := f.extendOfNorm e
  agrees := LinearMap.extendOfNorm_eq he ⟨1,fun a => by rw [one_mul]; exact hf a⟩
  bound a := by
    simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le (e := e) (f := f) he 1
      (fun b => by rw [one_mul]; exact hf b) a

include hiso in
def greenReducedOperatorExtension : GreenLinearExtension
    (𝕜 := 𝕜) (P := C(G,A)) (B := ↥R) (D := (M).adjointable)
    (normedB := greenReducedNormedAdd (μ := μ) (α := α) (ρ := ρ) (hρ := hρ) (hstar := hstar))
    (normedD := greenAdjointableNormedAdd (𝕜 := 𝕜) (A := A) (μ := μ))
    (spaceB := greenReducedSpace (μ := μ) (α := α) (ρ := ρ) (hρ := hρ) (hstar := hstar))
    (spaceD := greenAdjointableSpace (𝕜 := 𝕜) (A := A) (μ := μ))
    (greenReducedCoefficient α μ ρ hρ hstar) (greenCoeffOperator α μ) :=
  greenLinearExtension (𝕜 := 𝕜) (P := C(G,A)) (B := ↥R) (D := (M).adjointable)
    (normedB := greenReducedNormedAdd (μ := μ) (α := α) (ρ := ρ) (hρ := hρ) (hstar := hstar))
    (normedD := greenAdjointableNormedAdd (𝕜 := 𝕜) (A := A) (μ := μ))
    (spaceB := greenReducedSpace (μ := μ) (α := α) (ρ := ρ) (hρ := hρ) (hstar := hstar))
    (spaceD := greenAdjointableSpace (𝕜 := 𝕜) (A := A) (μ := μ))
    (greenReducedCoefficient α μ ρ hρ hstar) (greenCoeffOperatorLinear α μ)
    (greenReducedCoefficient_dense α μ ρ hρ hstar)
    (greenReducedCoefficient_bound α μ ρ hρ hstar hiso)

include hiso in
abbrev greenReducedOperatorCLM : ↥R →L[𝕜] (M).adjointable :=
  GreenLinearExtension.map
    (normedD := greenAdjointableNormedAdd (𝕜 := 𝕜) (A := A) (μ := μ))
    (spaceD := greenAdjointableSpace (𝕜 := 𝕜) (A := A) (μ := μ))
    (greenReducedOperatorExtension α μ ρ hρ hstar hiso)

include hiso in
theorem greenReducedOperatorCLM_apply (f : C(G,A)) :
    greenReducedOperatorCLM α μ ρ hρ hstar hiso (greenReducedCoefficient α μ ρ hρ hstar f) =
      greenCoeffOperator α μ f :=
  GreenLinearExtension.agrees
    (normedD := greenAdjointableNormedAdd (𝕜 := 𝕜) (A := A) (μ := μ))
    (spaceD := greenAdjointableSpace (𝕜 := 𝕜) (A := A) (μ := μ))
    (greenReducedOperatorExtension α μ ρ hρ hstar hiso) f

include hiso in
theorem greenReducedOperatorCLM_bound (x : ↥R) : ‖greenReducedOperatorCLM α μ ρ hρ hstar hiso x‖ ≤ ‖x‖ :=
  GreenLinearExtension.bound
    (normedD := greenAdjointableNormedAdd (𝕜 := 𝕜) (A := A) (μ := μ))
    (spaceD := greenAdjointableSpace (𝕜 := 𝕜) (A := A) (μ := μ))
    (greenReducedOperatorExtension α μ ρ hρ hstar hiso) x

def greenExtendRepresentation {P B D : Type*} [NonUnitalNormedRing B] [NonUnitalNormedRing D]
    [Module 𝕜 B] [Module 𝕜 D] [Star B] [Star D] [ContinuousStar B] [ContinuousStar D]
    (U : B →L[𝕜] D) (e : P → B) (he : DenseRange e) (f : P → D) (hU : ∀ x, U (e x) = f x)
    (m : P → P → P) (s : P → P)
    (hem : ∀ x y, e (m x y) = e x * e y) (hes : ∀ x, e (s x) = star (e x))
    (hfm : ∀ x y, f (m x y) = f x * f y) (hfs : ∀ x, f (s x) = star (f x)) :
    B →⋆ₙₐ[𝕜] D where
  toFun := U
  map_zero' := map_zero U
  map_add' := map_add U
  map_smul' := map_smul U
  map_mul' := by
    refine he.induction_on₂ (isClosed_eq (U.continuous.comp (continuous_fst.mul continuous_snd))
      ((U.continuous.comp continuous_fst).mul (U.continuous.comp continuous_snd))) fun x y => ?_
    rw [← hem,hU,hU,hU,hfm]
  map_star' := by
    intro x
    refine he.induction_on x (isClosed_eq (U.continuous.comp continuous_star)
      (continuous_star.comp U.continuous)) fun y => ?_
    rw [← hes,hU,hU,hfs]

include hiso in
def greenReducedRepresentation : ↥R →⋆ₙₐ[𝕜] (M).adjointable := by
  let E := greenReducedCoefficient α μ ρ hρ hstar
  let U : ↥R →L[𝕜] (M).adjointable := greenReducedOperatorCLM α μ ρ hρ hstar hiso
  let q := regularHaarStarComparison α μ ρ hρ hstar
  have eh : ∀ b, E b = q (compactHaarClass α μ b) := fun _ => rfl
  have hm (f b : C(G,A)) : E (compactHaarConvolution α μ f b) = E f * E b := by
    rw [eh,eh,eh,compactHaarClass_mul,map_mul]
  have hs (f : C(G,A)) : E (greenCoeffStar α f) = star (E f) :=
    (congrArg q (greenCoeffStar_class α μ f)).trans (map_star q (compactHaarClass α μ f))
  have hU (f : C(G,A)) : U (E f) = greenCoeffOperator α μ f :=
    greenReducedOperatorCLM_apply α μ ρ hρ hstar hiso f
  exact greenExtendRepresentation (𝕜 := 𝕜) (B := ↥R) (D := (M).adjointable) U E
    (greenReducedCoefficient_dense α μ ρ hρ hstar) (greenCoeffOperator α μ)
    hU (compactHaarConvolution α μ) (greenCoeffStar α)
    hm hs (greenCoeffOperator_mul α μ) (greenCoeffOperator_star α μ)

include hiso in
theorem greenReducedRepresentation_compact (x : ↥R) :
    (greenReducedRepresentation α μ ρ hρ hstar hiso x).val ∈ (M).compactOperators := by
  let U := greenReducedOperatorCLM α μ ρ hρ hstar hiso
  let e := greenReducedCoefficient α μ ρ hρ hstar
  change (U x).val ∈ (M).compactOperators
  refine (greenReducedCoefficient_dense α μ ρ hρ hstar).induction_on x
    ((M).isClosed_compactOperators.preimage (continuous_subtype_val.comp U.continuous)) fun f => ?_
  change (U (e f)).val ∈ (M).compactOperators
  have h := greenReducedOperatorCLM_apply α μ ρ hρ hstar hiso f
  change U (e f) = _ at h
  rw [h]
  exact greenKernelOperator_compact μ (greenInvariantKernel α f)

end Bost.Criterion.Haar
