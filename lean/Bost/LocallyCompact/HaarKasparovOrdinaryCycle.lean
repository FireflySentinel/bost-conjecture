module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.Analytic.CornerKasparovCycle
public import Bost.LocallyCompact.HaarKasparovDescentGrading
public import Bost.LocallyCompact.HaarKasparovLeftRepresentation
public import Bost.LocallyCompact.HaarLinkingCountableGeneration
public import Bost.LocallyCompact.HaarLinkingRepresentation

@[expose] public section

noncomputable section
open Filter Set TopologicalSpace MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local notation "E" => c.E
local notation "X" => c.E.NormContinuousEndomorphismAlgebra
local notation "Y" => c.E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "λ₁" => c.E.linkingModule.normContinuousEndomorphismAction
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "ρₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le (ρ)
local notation "P" => haarRegularCovariant λ₁ μ (ρₙ) (hρ)
local notation "φ" => c.toKasparovCycle.haarLeftLinkingCoefficient
local notation "ρA" => NonUnitalStarAlgHom.comp (ρ) (φ)
local notation "ρAₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρA)
local notation "hρA" => NonUnitalStarAlgHom.norm_apply_le (ρA)
local notation "p₀" => CovariantRepresentation.representation (P) c.E.linkingFirstMultiplier
local notation "q₀" => CovariantRepresentation.representation (P) c.E.linkingSecondMultiplier
local notation "S" => c.E.reducedCompactLinkingAlgebra μ
local notation "Bᵣ" => restrictedCoefficientCorner (q₀) (c.E.regularLinkingSecondProjection_star μ) S
local notation "Aᵣ" => reducedHaarStarSubalgebra α μ (ρAₙ) (hρA) (map_star (ρA))
local notation "H₀" => HaarL2 (H := faithfulCoefficientHilbert Y) μ
local notation "Pₐ" => haarRegularCovariant α μ (ρAₙ) (hρA)


def leftRegularComparison (a : HaarCrossedProduct α μ) : ↥(Aᵣ) :=
  ⟨(Pₐ).integratedHaarAlgHom μ a, subset_closure ⟨a, rfl⟩⟩

omit [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
theorem leftRegularComparison_val (a : HaarCrossedProduct α μ) :
    (c.leftRegularComparison μ a).val = (P).integratedHaarAlgHom μ (c.linkingLeftHaarMap μ a) :=
  regularIntegrated_mapCoefficients μ (φ) c.toKasparovCycle.haarLeftLinkingCoefficient_equivariant (ρ) a

omit [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
theorem denseRange_leftRegularComparison : DenseRange (c.leftRegularComparison μ) :=
  denseRange_regularHaarStarComparison α μ (ρAₙ) (hρA) (map_star (ρA))

omit [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] in
theorem leftRegular_mem_upper (a : ↥(Aᵣ)) :
    a.val ∈ (E).haarAdjointableLinkingUpperCorner μ :=
  (c.toKasparovCycle.haarDescendedLeftCoefficientMap μ a).property

theorem leftRegularAmbient_even (a : ↥(Aᵣ)) :
    (E).regularFirstMultiplierHom μ c.normContinuousGrading * a.val =
      a.val * (E).regularFirstMultiplierHom μ c.normContinuousGrading := by
  let Γ := (E).regularFirstMultiplierHom μ c.normContinuousGrading
  let Q : ↥(Aᵣ) → (H₀ →L[ℂ] H₀) := Subtype.val
  have hQ : Continuous Q := continuous_subtype_val
  have hclosed : IsClosed {x : ↥(Aᵣ) | Γ*Q x = Q x*Γ} :=
    isClosed_eq (continuous_const.mul hQ) (hQ.mul continuous_const)
  apply closure_minimal _ hclosed (c.denseRange_leftRegularComparison μ a)
  rintro _ ⟨f,rfl⟩
  change Γ*(c.leftRegularComparison μ f).val = (c.leftRegularComparison μ f).val*Γ
  rw [c.leftRegularComparison_val μ f]
  exact c.regularGrading_commutes_integrable μ f

set_option backward.isDefEq.respectTransparency false in
def haarOrdinaryKasparovCycle [SeparableSpace B]
    (hF : Continuous fun g : G => (E).translate g c.operator) :=
  let T := (E).mkNormContinuousEndomorphism c.operator hF
  let γ := c.normContinuousGrading
  let M := (E).regularFirstMultiplierHom μ
  let d := c.leftRegularComparison μ
  let Q := CornerHasCompactAction (p₀) (q₀) ((E).regularLinkingSecondProjection_star μ) S
    ((E).isClosed_reducedCompactLinkingAlgebra μ)
  have hΓ : star γ = γ := c.normContinuousGrading_star
  have hΓ₂ : γ*γ = 1 := c.normContinuousGrading_square
  have hodd : γ*T = -(T*γ) := (E).normContinuousEndomorphism_injective c.operator_odd
  have hFstar : star (M T) = M (star T) := (map_star M T).symm
  have hΓstar : star (M γ) = M γ := (map_star M γ).symm.trans (congrArg M hΓ)
  have hpΓ : (p₀)*M γ = M γ := (E).regularFirstMultiplierHom_left μ γ
  have hpF : (p₀)*M T = M T := (E).regularFirstMultiplierHom_left μ T
  have hpΓstar : (p₀)*star (M γ) = star (M γ) :=
    (congrArg ((p₀)* ·) hΓstar).trans (hpΓ.trans hΓstar.symm)
  have hpFstar : (p₀)*star (M T) = star (M T) :=
    (congrArg ((p₀)* ·) hFstar).trans (((E).regularFirstMultiplierHom_left μ (star T)).trans hFstar.symm)
  have hOne : M 1 = (p₀) := (E).regularFirstMultiplierHom_one μ
  have hΓΓ : M γ*M γ = (p₀) := (map_mul M γ γ).symm.trans ((congrArg M hΓ₂).trans hOne)
  have hodd₀ : M γ*M T = -(M T*M γ) := calc
    _ = M (γ*T) := (map_mul M γ T).symm
    _ = M (-(T*γ)) := congrArg M hodd
    _ = -(M (T*γ)) := map_neg M (T*γ)
    _ = _ := congrArg Neg.neg (map_mul M T γ)
  have hSquare : M T*M T-(p₀) = M (T*T-1) :=
    (congrArg₂ Sub.sub (map_mul M T T).symm hOne.symm).trans (map_sub M (T*T) 1).symm
  have hAdjoint : M T-star (M T) = M (T-star T) :=
    (congrArg (M T - ·) hFstar).trans (map_sub M T (star T)).symm
  have hd : Dense (range d) := c.denseRange_leftRegularComparison μ
  cornerSubalgebraKasparovCycle (D := H₀ →L[ℂ] H₀)
    (p₀) (q₀) ((E).regularLinkingSecondProjection_star μ) S
    ((E).isClosed_reducedCompactLinkingAlgebra μ) (Aᵣ) isClosed_closure
    (fun a => (c.leftRegular_mem_upper μ a).2.1)
    (fun a x hx => (E).reducedCompactLinking_mul_mem μ (c.leftRegular_mem_upper μ a).1 hx)
    (M γ) (M T) hpΓ hpF hpΓstar hpFstar
    (fun _ hx => (E).regularFirstMultiplierHom_mul_mem μ γ _ hx)
    (fun _ hx => (E).regularFirstMultiplierHom_mul_mem μ T _ hx)
    (fun x hx => by rw [hΓstar]; exact (E).regularFirstMultiplierHom_mul_mem μ γ x hx)
    (fun x hx => by rw [hFstar]; exact (E).regularFirstMultiplierHom_mul_mem μ (star T) x hx)
    ((E).separableSpace_haarCompactLinkingModule μ c.countablyGenerated)
    hΓstar hΓΓ (c.leftRegularAmbient_even μ) hodd₀ (W := range d) hd
    (by
      rintro _ ⟨a,rfl⟩
      change Q (M T*(c.leftRegularComparison μ a).val -
        (c.leftRegularComparison μ a).val*M T)
      rw [c.leftRegularComparison_val μ a]
      exact c.haarRegularCommutator_has_compactAction μ hF a)
    (by
      rintro _ ⟨a,rfl⟩
      change Q ((M T*M T-(p₀))*(c.leftRegularComparison μ a).val)
      rw [c.leftRegularComparison_val μ a,hSquare]
      exact c.haarRegularSquareDefect_has_compactAction μ hF a)
    (by
      rintro _ ⟨a,rfl⟩
      change Q ((M T-star (M T))*(c.leftRegularComparison μ a).val)
      rw [c.leftRegularComparison_val μ a,hAdjoint]
      exact c.haarRegularAdjointDefect_has_compactAction μ hF a)

end Bost.Analytic.ContinuousKasparovCycle
