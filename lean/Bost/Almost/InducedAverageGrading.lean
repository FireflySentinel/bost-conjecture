module

public import Bost.Almost.InducedCycleFibre
public import Bost.LocallyCompact.HaarDescentCompactKernel

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open scoped BoundedContinuousFunction
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (K : Subgroup G)
    [MeasurableSpace K] [BorelSpace K] {B : Type*} [NonUnitalCStarAlgebra B]
    {β : IsometricAction ℂ K B} [β.PreservesStar] (E : EquivariantHilbertModule β)
    [E.StronglyContinuous] (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G))
    (P : InducedCutoffPartition K μ hK)

set_option backward.isDefEq.respectTransparency false

omit [β.PreservesStar] in
theorem inducedAverageAt_odd (Γ T : E.hilbert.adjointable)
    (hΓ : ∀ k : K, E.translate k Γ = Γ) (hodd : Γ*T = -(T*Γ)) (g : G) :
    Γ.val * (inducedAverageAt K E μ hK P T g).val = -((inducedAverageAt K E μ hK P T g).val*Γ.val) := by
  have hΓ' (k : K) : E.translateMap k Γ.val = Γ.val := congrArg Subtype.val (hΓ k)
  have hodd' (k : K) : Γ.val * E.translateMap k T.val = -(E.translateMap k T.val*Γ.val) := by
    have h : Γ.val*T.val = -(T.val*Γ.val) := congrArg Subtype.val hodd
    have hk := congrArg (E.translateMap k) h
    rw [map_neg,E.translateMap_mul,E.translateMap_mul,hΓ'] at hk
    exact hk
  apply ContinuousLinearMap.ext
  intro x
  let f : K → E.hilbert.V := fun k => P.kernel g k • E.translateMap k T.val x
  have hf : Integrable f μ := inducedAverage_integrable K E μ hK P T.val g x
  have he : (∫ k : K, (Γ.val.restrictScalars ℝ) (f k) ∂μ) = Γ.val (∫ k : K, f k ∂μ) :=
    @ContinuousLinearMap.integral_comp_comm K E.hilbert.V E.hilbert.V _ μ ℝ _ _ _ _ _ _ _ _ _ (Γ.val.restrictScalars ℝ) f hf
  change Γ.val (∫ k : K, P.kernel g k • E.translateMap k T.val x ∂μ) =
    -(∫ k : K, P.kernel g k • E.translateMap k T.val (Γ.val x) ∂μ)
  rw [← he,← integral_neg]
  apply integral_congr_ae
  apply ae_of_all
  intro k
  change Γ.val (P.kernel g k • E.translateMap k T.val x) = -(P.kernel g k • E.translateMap k T.val (Γ.val x))
  rw [map_smul_of_tower]
  have hh := congrArg (fun S : E.hilbert.V →L[ℂ] E.hilbert.V => S x) (hodd' k)
  change Γ.val (E.translateMap k T.val x) = -(E.translateMap k T.val (Γ.val x)) at hh
  rw [hh,smul_neg]

end Bost.Lafforgue.Dirac
