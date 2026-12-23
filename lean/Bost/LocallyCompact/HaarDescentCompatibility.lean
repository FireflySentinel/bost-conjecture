module

public import Bost.LocallyCompact.HaarDescentOperator
public import Bost.LocallyCompact.HaarDescentIntegrated

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact EquivariantHilbertModule CovariantRepresentation

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [R1Space G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
    [α.StronglyContinuous] [β.StronglyContinuous] (c : ContinuousKasparovCycle α β)
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ 𝕜 c.E.hilbert.V]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

local notation "V" => c.E.hilbert.V
local notation "W" => Lp V 1 μ
local notation "P" => c.toKasparovCycle.covariantRepresentation

omit [R1Space G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [CompleteSpace A] [CStarRing A] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [α.StronglyContinuous] in
omit [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower ℝ 𝕜 c.E.hilbert.V] in
private theorem haarRight_translate (g : G) {x : G → V} {b : G → B}
    (hx : Integrable x μ) (hb : Integrable b μ) :
    c.E.haarRight μ (fun t => c.E.act g (x (g⁻¹*t))) b =ᵐ[μ] fun h => c.E.act g (c.E.haarRight μ x b (g⁻¹*h)) := by
  have h := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae
    (c.E.integrable_haarRightKernel μ hx hb).prod_left_ae
  filter_upwards [h] with t ht
  let L : V →L[𝕜] V := (c.E.act g).toLinearIsometry.toContinuousLinearMap
  change (∫ s, c.E.haarRightKernel (fun u => c.E.act g (x (g⁻¹*u))) b (s,t) ∂μ) =
    L (∫ s, c.E.haarRightKernel x b (s,g⁻¹*t) ∂μ)
  rw [← L.integral_comp_comm ht]
  rw [← integral_mul_left_eq_self (fun s => c.E.haarRightKernel (fun u => c.E.act g (x (g⁻¹*u))) b (s,t)) g]
  apply integral_congr_ae (ae_of_all _ fun s => ?_)
  change c.E.hilbert.right (β (g*s) (b ((g*s)⁻¹*t))) (c.E.act g (x (g⁻¹*(g*s)))) =
    c.E.act g (c.E.hilbert.right (β s (b (s⁻¹*(g⁻¹*t)))) (x s))
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, c.E.act_right, β.mul_apply]

omit [R1Space G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [CStarRing A] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [α.StronglyContinuous] in
omit [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower ℝ 𝕜 c.E.hilbert.V] in
theorem haarDescentGroup_right (g : G) (x : W) (b : HaarCrossedProduct β μ) :
    haarDescentGroup P μ g (c.E.haarL1Right μ x b) = c.E.haarL1Right μ (haarDescentGroup P μ g x) b := by
  apply Lp.ext
  have hx := haarDescentGroup_ae P μ g x
  have hcongr := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (c.E.haarL1Right_ae μ x b)
  calc
    (haarDescentGroup P μ g (c.E.haarL1Right μ x b) : G → V) =ᵐ[μ]
        fun h => c.E.act g (c.E.haarRight μ x b (g⁻¹*h)) :=
      (haarDescentGroup_ae P μ g _).trans (hcongr.mono fun _ hh => congrArg (c.E.act g) hh)
    _ =ᵐ[μ] c.E.haarRight μ (fun t => c.E.act g (x (g⁻¹*t))) b :=
      (c.haarRight_translate μ g (L1.integrable_coeFn x) b.integrable).symm
    _ =ᵐ[μ] (c.E.haarL1Right μ (haarDescentGroup P μ g x) b : G → V) :=
      ((c.E.haarL1Right_ae μ _ _).trans (c.E.haarRight_congr μ hx EventuallyEq.rfl)).symm

private def representedOperator (a : A) : c.E.hilbert.adjointable :=
  ⟨c.representation a, c.representation (star a), c.representation_star a⟩

omit [R1Space G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [CStarRing A] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [α.StronglyContinuous] in
omit [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower ℝ 𝕜 c.E.hilbert.V] in
theorem haarDescentHomogeneous_right (g : G) (a : A) (x : W) (b : HaarCrossedProduct β μ) :
    (haarDescentCovariant P μ).homogeneous g a (c.E.haarL1Right μ x b) =
      c.E.haarL1Right μ ((haarDescentCovariant P μ).homogeneous g a x) b := by
  change c.E.haarL1Operator μ (c.representedOperator a) (haarDescentGroup P μ g (c.E.haarL1Right μ x b)) =
    c.E.haarL1Right μ (c.E.haarL1Operator μ (c.representedOperator a) (haarDescentGroup P μ g x)) b
  rw [c.haarDescentGroup_right, c.E.haarL1Operator_right]

variable [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

omit [IsScalarTower ℝ 𝕜 B] in
omit [IsScalarTower ℝ 𝕜 A] [CStarRing A] in
theorem haarDescentIntegrated_right (a : HaarCrossedProduct α μ) (x : W) (b : HaarCrossedProduct β μ) :
    haarDescentIntegrated P μ a (c.E.haarL1Right μ x b) =
      c.E.haarL1Right μ (haarDescentIntegrated P μ a x) b := by
  let Q := haarDescentCovariant P μ
  change (∫ g, Q.homogeneous g (a g) (c.E.haarL1Right μ x b) ∂μ) =
    c.E.haarL1RightOp μ b (∫ g, Q.homogeneous g (a g) x ∂μ)
  rw [← (c.E.haarL1RightOp μ b).integral_comp_comm (Q.integrable_homogeneous_apply μ a.integrable x)]
  exact integral_congr_ae (ae_of_all _ fun g => c.haarDescentHomogeneous_right μ g (a g) x b)

end Bost.Analytic.ContinuousKasparovCycle
