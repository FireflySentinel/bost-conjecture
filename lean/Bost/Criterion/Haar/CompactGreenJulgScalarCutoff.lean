module

public import Bost.Criterion.Haar.CompactGreenJulgAction
public import Bost.Criterion.Haar.CompactGreenJulgRepresentation
public import Bost.LocallyCompact.UniversalReducedCrossedProduct
public import Bost.Analytic.GradedMultiplierCycle

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic Statement LocallyCompact MeasureTheory MeasureTheory.Measure Set

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]

local instance greenConstantMeasureRegular : μ.Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
local instance greenConstantFact : Fact (IsCStar ℂ B) := ⟨cstar_isCStar_generic B⟩
local notation "τ" => (IsometricAction.trivial : IsometricAction ℂ G B)
local instance greenConstantTrivialSC : IsometricAction.StronglyContinuous τ := ⟨fun _ => continuous_const⟩
local instance greenConstantTrivialStar : IsometricAction.PreservesStar τ := ⟨fun _ _ => rfl⟩
local notation "M" => greenRegularModule (𝕜 := ℂ) (B := B) μ
local notation "E" => greenRegularEquivariant τ μ
local notation "J" => greenContinuousEmbed (𝕜 := ℂ) (B := B) μ
local notation "R" => UniversalReducedHaarCrossedProduct τ μ
local instance greenConstantReducedCStar : NonUnitalCStarAlgebra ↥R := universalReducedHaarCStarAlgebra τ μ
local notation "ρ" => faithfulCoefficientRepresentation B
local notation "ρn" => NonUnitalStarAlgHom.toNonUnitalAlgHom ρ
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le ρ
local notation "hstar" => map_star ρ
local notation "hiso" => NonUnitalStarAlgHom.norm_map ρ (faithfulCoefficientRepresentation_injective B)
local notation "O" => greenReducedOperatorCLM τ μ ρn hρ hstar hiso

abbrev greenConstantVector (b : B) : (M).V := J (ContinuousMap.const G b)

omit [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] in
theorem greenConstantVector_inner (b d : B) :
    (M).inner (greenConstantVector μ b) (greenConstantVector μ d)=star b*d := by
  rw [greenContinuousEmbed_inner]
  change (∫ _ : G, star b*d ∂μ)=star b*d
  rw [integral_const,probReal_univ,one_smul]

omit [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] in
theorem greenConstantVector_right (b d : B) :
    (M).right d (greenConstantVector μ b)=greenConstantVector μ (b*d) := by
  rw [greenContinuousEmbed_right]
  exact congrArg J (ContinuousMap.ext fun _ => rfl)

theorem greenConstantVector_fixed (g : G) (b : B) : (E).act g (greenConstantVector μ b)=greenConstantVector μ b := by
  change greenRegularActionCLM τ μ g (J (ContinuousMap.const G b)) = _
  rw [greenRegularActionCLM_embed] <;> rfl

def greenConstantCutoff (e : B) : ↥R :=
  universalRegularHaarComparison τ μ (compactHaarClass τ μ (ContinuousMap.const G e))

theorem greenConstantCutoff_rankOne (e : B) (he : e*star e=e) :
    (O (greenConstantCutoff μ e)).val =
      (M).rankOne (greenConstantVector μ e) (greenConstantVector μ e) := by
  have h := greenReducedOperatorCLM_apply τ μ ρn hρ hstar hiso (ContinuousMap.const G e)
  change O (greenConstantCutoff μ e) = greenCoeffOperator τ μ (ContinuousMap.const G e) at h
  rw [h]
  have hK : greenInvariantKernel τ (ContinuousMap.const G e) =
      greenRankKernel (ContinuousMap.const G e) (ContinuousMap.const G e) := by
    apply ContinuousMap.ext
    intro p
    exact he.symm
  change greenKernelOperator (𝕜 := ℂ) μ (greenInvariantKernel τ (ContinuousMap.const G e)) = _
  rw [hK,greenKernelOperator_rank]

theorem greenConstantCutoff_range (e : B) (he : ∀ b : B, e*b=b) (hs : star e=e) :
    range (O (greenConstantCutoff μ e)).val=range (greenConstantVector μ (B := B)) := by
  rw [greenConstantCutoff_rankOne μ e (he (star e) |>.trans hs)]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(M).inner (greenConstantVector μ e) y,by
      rw [HilbertModule.rankOne_apply,greenConstantVector_right,he]⟩
  · rintro ⟨b,rfl⟩
    refine ⟨greenConstantVector μ b,?_⟩
    rw [HilbertModule.rankOne_apply,greenConstantVector_inner,hs,he,greenConstantVector_right,he]

end Bost.Criterion.Haar
