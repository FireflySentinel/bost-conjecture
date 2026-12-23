module

public import Bost.Criterion.Haar.CompactGreenJulgAction
public import Bost.LocallyCompact.RealContractiveApproximateUnit
public import Bost.Analytic.HilbertModuleCountableGeneration
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact MeasureTheory MeasureTheory.Measure Filter Set Topology TopologicalSpace
open scoped InnerProductSpace

variable {𝕜 : Type} {A G H : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [StarRing A] [CStarRing A]
  [StarModule 𝕜 A] [Fact (Statement.IsCStar 𝕜 A)] [SeparableSpace A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.WeaklyRegular]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

local instance greenCountableReal : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
local instance greenCountableMulTower : IsScalarTower ℝ A A := ⟨fun r b d => smul_mul_assoc (r : 𝕜) b d⟩
local instance greenCountableSmulComm : SMulCommClass ℝ A A := ⟨fun r b d => smul_comm (r : 𝕜) b d⟩
local instance greenCountableRealHilbert : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
local instance greenCountableHilbertTower : IsScalarTower ℝ 𝕜 H := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

variable (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hstar : ∀ a, ρ (star a) = star (ρ a))
  (hiso : ∀ a, ‖ρ a‖ = ‖a‖)

private def greenRealRepresentation : A →⋆ₙₐ[ℝ] (H →L[ℝ] H) where
  toFun x := (ρ x).restrictScalars ℝ
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl
  map_mul' x y := by rw [map_mul]; rfl
  map_smul' r x := by
    change (ρ ((r : 𝕜) • x)).restrictScalars ℝ = r • (ρ x).restrictScalars ℝ
    rw [map_smul]
    rfl
  map_star' x := by
    rw [hstar]
    change (ρ x).adjoint.restrictScalars ℝ = ((ρ x).restrictScalars ℝ).adjoint
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro y z
    change RCLike.re ⟪(ρ x).adjoint y,z⟫_𝕜 = RCLike.re ⟪y,ρ x z⟫_𝕜
    exact congrArg RCLike.re (ContinuousLinearMap.adjoint_inner_left (ρ x) z y)

local notation "M" => greenRegularModule (𝕜 := 𝕜) (B := A) μ
local notation "J" => greenContinuousEmbed (𝕜 := 𝕜) (B := A) μ

include hstar hiso in
omit [SeparableSpace A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] [μ.WeaklyRegular] in
private theorem greenModule_dense_right (x : (M).V) :
    x ∈ closure (range (fun a : A => (M).right a x)) := by
  classical
  let σ := greenRealRepresentation ρ hstar
  have hσ : Isometry σ := AddMonoidHomClass.isometry_of_norm σ fun b => hiso b
  let a := (M).inner x x
  have hh (n : ℕ) : ∃ e : A, star e = e ∧ ‖e‖ ≤ 1 ∧ ‖a * e-a‖ < 1/((n : ℝ)+1) := by
    obtain ⟨e,he,hn,h⟩ := exists_real_represented_finiteApproximation σ hσ ({a} : Finset A)
      (ε := 1/((n : ℝ)+1)) (by positivity)
    exact ⟨e,he.star_eq,hn,(h a (Finset.mem_singleton_self a)).1⟩
  choose e hs hn ha using hh
  have hT : Tendsto (fun n => a * e n) atTop (𝓝 a) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (ha n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact mem_closure_of_tendsto ((M).tendsto_right_of_approximateUnit atTop e
      (Eventually.of_forall fun n => ⟨hs n,hn n⟩) x hT)
    (Eventually.of_forall fun n => mem_range_self (e n))

include hstar hiso in
theorem greenRegularModule_countablyGenerated : (M).CountablyGenerated := by
  let j := (J).mkContinuous 1 (fun b => by rw [one_mul]; exact greenContinuousEmbed_norm_le μ b)
  let : SeparableSpace (M).V := (greenContinuousEmbed_dense (𝕜 := 𝕜) (B := A) μ).separableSpace j.continuous
  obtain ⟨S,hS,hDense⟩ := exists_countable_dense (M).V
  apply (M).countablyGenerated_of_countable_span hS
    (fun x _ => greenModule_dense_right μ ρ hstar hiso x)
  exact hDense.mono fun x hx => Submodule.subset_span (Or.inl hx)

end Bost.Criterion.Haar
