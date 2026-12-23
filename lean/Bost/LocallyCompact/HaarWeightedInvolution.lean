module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarWeightedContractiveUnit
public import Bost.LocallyCompact.HaarInvolution

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact.WeightedHaarCrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [NormalSpace G]
    [MeasurableSpace G] [BorelSpace G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [StarRing A] [CStarRing A] [StarModule ℝ A]
    {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] [α.PreservesStar]
    {μ : Measure G} [IsHaarMeasure μ] [SFinite μ] [InnerRegular μ]
    {L : ContinuousLength G}

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local notation "W" => WeightedHaarCrossedProduct α μ L
local notation "B" => HaarCrossedProduct α μ

instance : Star W where
  star a := (star (show B from a) : B)

omit [NormalSpace G] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [StarModule ℝ A]
    [α.PreservesStar] in
theorem coe_star (a : W) : (star a : W) =ᵐ[μ] starRepresentative α a :=
  HaarCrossedProduct.coe_star α μ (show B from a)

omit [SecondCountableTopology G] [T2Space G] [NormalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [CompleteSpace A] [CStarRing A] [α.StronglyContinuous] [α.PreservesStar] in
private theorem starRepresentative_unweight (f : G → A) (g : G) :
    starRepresentative α (unweight L f) g = unweight L (starRepresentative α f) g := by
  simp only [starRepresentative, unweight, L.weight_inv, star_smul, star_trivial]
  have h := LinearMapClass.map_smul_of_tower (α.toContinuousLinearMap g)
    (L.weight g)⁻¹ (star (f g⁻¹))
  change α g ((L.weight g)⁻¹ • star (f g⁻¹)) = (L.weight g)⁻¹ • α g (star (f g⁻¹)) at h
  rw [h]
  exact smul_comm (modularCharacter g : ℝ) (L.weight g)⁻¹ (α g (star (f g⁻¹)))

theorem forgetWeight_star (a : W) :
    forgetWeight (star a) = star (forgetWeight a) := by
  apply HaarCrossedProduct.ext
  calc
    (forgetWeight (star a) : B) =ᵐ[μ] unweight L (star a : W) :=
      toUnweighted_coe (star a)
    _ =ᵐ[μ] unweight L (starRepresentative α a) :=
      (coe_star a).mono fun g hg => congrArg ((L.weight g)⁻¹ • ·) hg
    _ =ᵐ[μ] starRepresentative α (unweight L a) :=
      ae_of_all μ fun g => (starRepresentative_unweight (α := α) (L := L) a g).symm
    _ =ᵐ[μ] starRepresentative α (forgetWeight a) :=
      (starRepresentative_congr α μ (toUnweighted_coe a)).symm
    _ =ᵐ[μ] (star (forgetWeight a) : B) :=
      (HaarCrossedProduct.coe_star α μ (forgetWeight a)).symm

instance : StarRing W where
  star := star
  star_involutive a := by
    exact HaarCrossedProduct.star_star α μ (show B from a)
  star_add a b := by
    exact HaarCrossedProduct.star_add α μ (show B from a) (show B from b)
  star_mul a b := by
    apply toUnweighted_injective
    change forgetWeight (star (a * b)) = forgetWeight (star b * star a)
    rw [forgetWeight_star, forgetWeight_mul, star_mul, forgetWeight_mul,
      forgetWeight_star, forgetWeight_star]

instance : NormedStarGroup W where
  norm_star_le a := (HaarCrossedProduct.norm_star α μ (show B from a)).le


theorem exists_contractingRightApproximation {l : Filter A}
    (hl : l.IsApproximateUnit) (hNorm : ∀ᶠ e in l, ‖e‖ ≤ 1)
    (a : W) {ε : ℝ} (hε : 0 < ε) : ∃ b : W, ‖b‖ ≤ 1 ∧ ‖a * b - a‖ < ε :=
  BanachPair.rightApproximation_of_left
    (exists_weightedHaar_contractingLeftApproximation α μ L hl hNorm) a hε

end Bost.LocallyCompact.WeightedHaarCrossedProduct
