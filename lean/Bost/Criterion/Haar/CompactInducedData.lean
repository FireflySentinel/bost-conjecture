module

public import Bost.Lafforgue.Dirac.Induced
public import Bost.LocallyCompact.CompactInducedCoefficients
public import Bost.Analytic.KasparovCoefficientEquiv

@[expose] public noncomputable section

open Filter Set Topology
open scoped Classical ZeroAtInfty BoundedContinuousFunction

namespace Bost.Criterion.Haar

open Analytic Lafforgue.Dirac

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  (K : Subgroup G) (hK : IsCompact (K : Set G))
  (β : IsometricAction 𝕜 K A) [β.PreservesStar]

def inducedToCompact (f : Induced K β) : CompactInducedCoefficients β where
  val := {
    toContinuousMap := f.val.toContinuousMap
    zero_at_infty' := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨D,hD,hsmall⟩ := f.vanishes ε hε
      have hq : Tendsto (QuotientGroup.mk : G → G ⧸ K) (cocompact G) (cocompact (G ⧸ K)) :=
        (map_cocompact_compactCosetProjection K hK).le
      filter_upwards [hq.eventually hD.compl_mem_cocompact] with g hg
      rw [dist_zero_right]
      exact hsmall g hg }
  property := f.property.1

def compactToInduced (f : CompactInducedCoefficients β) : Induced K β :=
  ⟨f.val.toBCF,f.property,fun ε hε => by
    let n := compactInducedNormSection β hK f
    have h : ∀ᶠ x : G ⧸ K in cocompact _, ‖n x‖ < ε := by
      simpa only [dist_zero_right] using Metric.tendsto_nhds.mp (zero_at_infty n) ε hε
    obtain ⟨D,hD,hsmall⟩ := mem_cocompact.mp h
    refine ⟨D,hD,fun g hg => ?_⟩
    change ‖f.val g‖ < ε
    have he := hsmall hg
    change ‖n (QuotientGroup.mk g)‖ < ε at he
    rw [compactInducedNormSection_apply] at he
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using he⟩

def compactInducedEquiv : IsometricStarAlgebraEquiv 𝕜 (Induced K β) (CompactInducedCoefficients β) where
  toLinearIsometryEquiv := {
    toFun := inducedToCompact K hK β
    invFun := compactToInduced K hK β
    left_inv f := Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
    right_inv f := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
    map_add' f g := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
    map_smul' r f := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
    norm_map' f := by
      change ‖(inducedToCompact K hK β f).val‖ = ‖f.val‖
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      rfl }
  map_mul f g := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_star f := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)

theorem compactInducedEquiv_equivariant (g : G) (f : Induced K β) :
    (compactInducedEquiv K hK β).toLinearIsometryEquiv (inducedAction K β g f) =
      compactInducedCoefficientAction β g ((compactInducedEquiv K hK β).toLinearIsometryEquiv f) :=
  Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)

end Bost.Criterion.Haar
