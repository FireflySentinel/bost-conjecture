module

public import Bost.LocallyCompact.HaarDescentCompactKernel
public import Bost.LocallyCompact.HaarDescentCompatibility

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact CovariantRepresentation EquivariantHilbertModule

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [R1Space G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : ContinuousKasparovCycle α β)
    (μ : Measure G) [IsMulLeftInvariant μ]

local notation "P" => c.toKasparovCycle.covariantRepresentation
local notation "V" => c.E.hilbert.V
local notation "W" => Lp V 1 μ

omit [CStarRing A] in
private theorem homogeneous_commutator (g : G) (a : A) (x : W) :
    (c.operator.val.compLpL 1 μ) ((haarDescentCovariant P μ).homogeneous g a x) -
      (haarDescentCovariant P μ).homogeneous g a ((c.operator.val.compLpL 1 μ) x) =
      (c.haarTwistedCommutator g a).compLpL 1 μ (haarDescentGroup P μ g x) := by
  let F := c.operator.val
  let Q := c.representation a
  let U := haarDescentGroup P μ g
  let T := c.haarTwistedCommutator g a
  change F.compLpL 1 μ (Q.compLpL 1 μ (U x)) - Q.compLpL 1 μ (U (F.compLpL 1 μ x)) = T.compLpL 1 μ (U x)
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (F.compLpL 1 μ (Q.compLpL 1 μ (U x))) (Q.compLpL 1 μ (U (F.compLpL 1 μ x))),
    F.coeFn_compLpL (Q.compLpL 1 μ (U x)), Q.coeFn_compLpL (U x),
    Q.coeFn_compLpL (U (F.compLpL 1 μ x)), haarDescentGroup_ae P μ g x,
    haarDescentGroup_ae P μ g (F.compLpL 1 μ x),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (F.coeFn_compLpL x),
    T.coeFn_compLpL (U x)] with h hh hF hQ hQ' hU hU' hF' hT
  change (F.compLpL 1 μ (Q.compLpL 1 μ (U x)) - Q.compLpL 1 μ (U (F.compLpL 1 μ x))) h =
    (T.compLpL 1 μ (U x)) h
  rw [hh, Pi.sub_apply, hF, hQ, hQ', hT, hU, hU', hF']
  change F (Q (c.E.act g (x (g⁻¹*h)))) - Q (c.E.act g (F (x (g⁻¹*h)))) =
    (F * Q - Q * c.E.translateMap g F) (c.E.act g (x (g⁻¹*h)))
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, c.E.translateMap_apply,
    ← c.E.act_mul, inv_mul_cancel, c.E.act_one]

variable [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [SFinite μ]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [α.StronglyContinuous] [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ 𝕜 c.E.hilbert.V]

theorem haarDescentIntegrated_commutator_apply (a : HaarCrossedProduct α μ) (x : W) :
    (c.operator.val.compLpL 1 μ) (haarDescentIntegrated P μ a x) -
      haarDescentIntegrated P μ a ((c.operator.val.compLpL 1 μ) x) =
      ∫ g, (c.haarTwistedCommutator g (a g)).compLpL 1 μ (haarDescentGroup P μ g x) ∂μ := by
  let Q := haarDescentCovariant P μ
  let F := c.operator.val.compLpL 1 μ
  have hx := Q.integrable_homogeneous_apply μ a.integrable x
  have hFx := Q.integrable_homogeneous_apply μ a.integrable (F x)
  change F (∫ g, Q.homogeneous g (a g) x ∂μ) - (∫ g, Q.homogeneous g (a g) (F x) ∂μ) = _
  rw [← F.integral_comp_comm hx, ← integral_sub (F.integrable_comp hx) hFx]
  exact integral_congr_ae (ae_of_all _ fun g => c.homogeneous_commutator μ g (a g) x)

omit [CStarRing A] in
theorem haarDescentIntegrated_leftOperator_apply (R : V →L[𝕜] V) (a : HaarCrossedProduct α μ) (x : W) :
    (R.compLpL 1 μ) (haarDescentIntegrated P μ a x) =
      ∫ g, (R * c.representation (a g)).compLpL 1 μ (haarDescentGroup P μ g x) ∂μ := by
  let Q := haarDescentCovariant P μ
  let T := R.compLpL 1 μ
  have hx := Q.integrable_homogeneous_apply μ a.integrable x
  change T (∫ g, Q.homogeneous g (a g) x ∂μ) = _
  rw [← T.integral_comp_comm hx]
  apply integral_congr_ae
  filter_upwards with g
  let y := haarDescentGroup P μ g x
  let S := c.representation (a g)
  change T (S.compLpL 1 μ y) = (R * S).compLpL 1 μ y
  apply Lp.ext
  filter_upwards [R.coeFn_compLpL (S.compLpL 1 μ y), S.coeFn_compLpL y, (R * S).coeFn_compLpL y] with h hR hS hRS
  change (R.compLpL 1 μ (S.compLpL 1 μ y)) h = ((R*S).compLpL 1 μ y) h
  rw [hR,hS,hRS]
  rfl

end Bost.Analytic.ContinuousKasparovCycle
