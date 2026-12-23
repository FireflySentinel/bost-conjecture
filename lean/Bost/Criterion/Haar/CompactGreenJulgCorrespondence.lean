module

public import Bost.Criterion.Haar.CompactGreenJulgRepresentation
public import Bost.Criterion.Haar.CompactGreenJulgCountable
public import Bost.Criterion.Haar.CompactGreenJulgFixedSections
public import Bost.KK.Descent.Factorization.CompactRepresentation

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement MeasureTheory MeasureTheory.Measure TopologicalSpace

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

local instance greenCorrReal : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
local instance greenCorrTower : IsScalarTower ℝ 𝕜 A := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance greenCorrMulTower : IsScalarTower ℝ A A := ⟨fun r b d => smul_mul_assoc (r : 𝕜) b d⟩
local instance greenCorrSmulComm : SMulCommClass ℝ A A := ⟨fun r b d => smul_comm (r : 𝕜) b d⟩
local instance greenCorrStarReal : StarModule ℝ A := ⟨fun r b => by
  change star ((r : 𝕜) • b) = (r : 𝕜) • star b
  rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]⟩

local notation "R" => reducedHaarStarSubalgebra α μ ρ hρ hstar
local notation "E" => greenRegularEquivariant α μ
local notation "M" => greenRegularModule (𝕜 := 𝕜) (B := A) μ
local notation "J" => greenContinuousEmbed (𝕜 := 𝕜) (B := A) μ

theorem greenRegular_fixedPairingClass (b d : C(G,A)) :
    compactHaarClass α μ (greenFixedCoefficient α (E) (J b) (J d)) =
      star (compactHaarClass α μ (greenCrossedVector α b)) * compactHaarClass α μ (greenCrossedVector α d) := by
  let : IsInvInvariant μ := compactHaarProbability_isInvInvariant μ
  rw [← greenCoeffStar_class,← compactHaarClass_mul]
  apply congrArg (compactHaarClass α μ)
  apply ContinuousMap.ext
  intro g
  rw [greenRegular_fixedCoefficient,compactHaarConvolution_apply]
  exact (greenCrossedVector_inner α μ b d g).symm

include hiso in
theorem greenReducedRepresentation_commutes (g : G) (x : ↥R) :
    (greenRegularActionCLM α μ g).comp (greenReducedRepresentation α μ ρ hρ hstar hiso x).val =
      (greenReducedRepresentation α μ ρ hρ hstar hiso x).val.comp (greenRegularActionCLM α μ g) := by
  let T := greenRegularActionCLM α μ g
  let U := greenReducedOperatorCLM α μ ρ hρ hstar hiso
  let S : ↥R → (M).V →L[𝕜] (M).V := fun a => (U a).val
  have hS : Continuous S := continuous_subtype_val.comp U.continuous
  change T * S x = S x * T
  refine (greenReducedCoefficient_dense α μ ρ hρ hstar).induction_on x
    (isClosed_eq (continuous_const.mul hS) (hS.mul continuous_const)) fun f => ?_
  have h := greenReducedOperatorCLM_apply α μ ρ hρ hstar hiso f
  change U (greenReducedCoefficient α μ ρ hρ hstar f) = _ at h
  change T * (U (greenReducedCoefficient α μ ρ hρ hstar f)).val =
    (U (greenReducedCoefficient α μ ρ hρ hstar f)).val * T
  rw [h]
  exact greenRegularActionCLM_covariant α μ f g

include hiso in
theorem greenReducedRepresentation_equivariant (g : G) (x : ↥R) :
    (E).translate g (greenReducedRepresentation α μ ρ hρ hstar hiso x) =
      greenReducedRepresentation α μ ρ hρ hstar hiso x := by
  let U := greenReducedRepresentation α μ ρ hρ hstar hiso x
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  change (E).act g (U.val ((E).act g⁻¹ z)) = U.val z
  have h := DFunLike.congr_fun (greenReducedRepresentation_commutes α μ ρ hρ hstar hiso g x)
    ((E).act g⁻¹ z)
  change (E).act g (U.val ((E).act g⁻¹ z)) = U.val ((E).act g ((E).act g⁻¹ z)) at h
  exact h.trans (congrArg U.val ((E).act_inv g z))

local instance greenReducedRingCStar : CStarRing ↥R := by
  refine ⟨fun x => ?_⟩
  change ‖x.val‖ * ‖x.val‖ ≤ ‖x.val.adjoint.comp x.val‖
  exact (ContinuousLinearMap.norm_adjoint_comp_self x.val).ge

include hiso in
def greenCompactCorrespondence [SeparableSpace A] :
    ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction 𝕜 G ↥R) α := by
  let τ : IsometricAction 𝕜 G ↥R := IsometricAction.trivial
  let : τ.StronglyContinuous := ⟨fun _ => continuous_const⟩
  exact KK.Factorization.compactRepContinuous (α := τ) (E)
    (greenRegularModule_countablyGenerated μ ρ hstar hiso)
    (greenReducedRepresentation α μ ρ hρ hstar hiso)
    (greenReducedOperatorCLM_bound α μ ρ hρ hstar hiso)
    (greenReducedRepresentation_equivariant α μ ρ hρ hstar hiso)
    (greenReducedRepresentation_compact α μ ρ hρ hstar hiso)

end Bost.Criterion.Haar
