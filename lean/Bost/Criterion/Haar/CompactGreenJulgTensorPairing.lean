module

public import Bost.Criterion.Haar.CompactGreenJulgCorrespondence

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement MeasureTheory MeasureTheory.Measure Filter TopologicalSpace

variable {𝕜 : Type} {A G H : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [StarRing A] [CStarRing A]
  [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] [α.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.WeaklyRegular] [μ.InnerRegular]
  (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
  (hstar : ∀ a, ρ (star a) = star (ρ a)) (hiso : ∀ a, ‖ρ a‖ = ‖a‖)
  (E : EquivariantHilbertModule α) [E.StronglyContinuous]

local instance greenTensorPairReal : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
local instance greenTensorPairTower : IsScalarTower ℝ 𝕜 A := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance greenTensorPairMulTower : IsScalarTower ℝ A A := ⟨fun r b d => smul_mul_assoc (r : 𝕜) b d⟩
local instance greenTensorPairSmulComm : SMulCommClass ℝ A A := ⟨fun r b d => smul_comm (r : 𝕜) b d⟩
local instance greenTensorPairStarReal : StarModule ℝ A := ⟨fun r b => by
  change star ((r : 𝕜) • b) = (r : 𝕜) • star b
  rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]⟩
local instance greenTensorPairModuleReal : NormedSpace ℝ E.hilbert.V :=
  NormedSpace.restrictScalars ℝ 𝕜 E.hilbert.V
local instance greenTensorPairModuleTower : IsScalarTower ℝ 𝕜 E.hilbert.V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "M" => greenRegularModule (𝕜 := 𝕜) (B := A) μ
local notation "J" => greenContinuousEmbed (𝕜 := 𝕜) (B := A) μ
local notation "R" => greenReducedRepresentation α μ ρ hρ hstar hiso

include hiso in
theorem greenTensorValue_inner_regular (x y : E.hilbert.V) (b d : C(G,A)) :
    E.hilbert.inner (greenTensorValue α E μ x b) (greenTensorValue α E μ y d) =
      (M).inner (J b) ((R (greenReducedCoefficient α μ ρ hρ hstar (greenFixedCoefficient α E x y))).val (J d)) := by
  let f := greenFixedCoefficient α E x y
  let K := greenInvariantKernel α f
  have hu := greenReducedOperatorCLM_apply α μ ρ hρ hstar hiso f
  change E.hilbert.inner (greenTensorValue α E μ x b) (greenTensorValue α E μ y d) =
    (M).inner (J b) ((greenReducedOperatorCLM α μ ρ hρ hstar hiso
      (greenReducedCoefficient α μ ρ hρ hstar f)).val (J d))
  rw [hu]
  change _ = (M).inner (J b) (greenKernelOperator μ K (J d))
  rw [greenKernelOperator_embed,greenContinuousEmbed_inner,greenTensorValue_inner]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  let L := (ContinuousLinearMap.mul 𝕜 A (star (b s))).restrictScalars ℝ
  let v := fun t : G => K (s,t) * d t
  have hv : Integrable v μ := ((K.continuous.comp (continuous_const.prodMk continuous_id)).mul
    d.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ t, L (v t) ∂μ := integral_congr_ae (ae_of_all _ fun t => by
      change star (b s) * K (s,t) * d t = star (b s) * (K (s,t) * d t)
      exact mul_assoc _ _ _)
    _ = _ := L.integral_comp_comm hv

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)]
  [T2Space G] [SecondCountableTopology G] [α.StronglyContinuous] [α.PreservesStar]
  [IsProbabilityMeasure μ] [μ.WeaklyRegular] [μ.InnerRegular] in
theorem greenTensorValue_operator (T : E.hilbert.adjointable)
    (hT : ∀ g z, T.val (E.act g z) = E.act g (T.val z)) (x : E.hilbert.V) (b : C(G,A)) :
    T.val (greenTensorValue α E μ x b) = greenTensorValue α E μ (T.val x) b := by
  let L := T.val.restrictScalars ℝ
  let u := greenTensorSection α E x b
  have hu : Integrable u μ := u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change L (∫ t, u t ∂μ) = _
  rw [← L.integral_comp_comm hu]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change T.val (E.hilbert.right (b t) (E.act t⁻¹ x)) =
    E.hilbert.right (b t) (E.act t⁻¹ (T.val x))
  rw [(E.hilbert.isAdjoint_star T).rightLinear,hT]

end Bost.Criterion.Haar
