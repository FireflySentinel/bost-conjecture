module

public import Bost.LocallyCompact.HaarDescentCompatibility
public import Bost.LocallyCompact.HaarDescentPairingLinear
public import Bost.LocallyCompact.IntegratedAdjoint

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact EquivariantHilbertModule CovariantRepresentation

section LeftInvariant

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [R1Space G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ 𝕜 c.E.hilbert.V]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

local notation "V" => c.E.hilbert.V
local notation "W" => Lp V 1 μ
local notation "P" => c.toKasparovCycle.covariantRepresentation

omit [SecondCountableTopology G] [R1Space G] [CStarRing A] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B] [β.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ 𝕜 c.E.hilbert.V] [SFinite μ] in
private theorem haarPairing_translate (g : G) (x y : G → V) (h : G) :
    c.E.haarPairing μ (fun t => c.E.act g (x (g⁻¹*t))) y h =
      c.E.haarPairing μ x (fun t => c.E.act g⁻¹ (y (g*t))) h := by
  let Q (t : G) := c.E.haarPairingKernel (fun t => c.E.act g (x (g⁻¹*t))) y (t,h)
  change (∫ t, Q t ∂μ) = _
  rw [← integral_mul_left_eq_self Q g]
  apply integral_congr_ae (ae_of_all _ fun t => ?_)
  change β (g*t)⁻¹ (c.E.hilbert.inner (c.E.act g (x (g⁻¹*(g*t)))) (y ((g*t)*h))) =
    β t⁻¹ (c.E.hilbert.inner (x t) (c.E.act g⁻¹ (y (g*(t*h)))))
  rw [inv_mul_cancel_left, mul_assoc, mul_inv_rev, β.mul_apply, ← c.E.act_inner,
    ← c.E.act_mul, inv_mul_cancel, c.E.act_one]

omit [R1Space G] [CStarRing A] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
omit [CompleteSpace B] [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ 𝕜 c.E.hilbert.V] in
theorem haarDescentGroup_pairing (g : G) (x y : W) :
    c.E.haarL1Pairing μ (haarDescentGroup P μ g x) y = c.E.haarL1Pairing μ x (haarDescentGroup P μ g⁻¹ y) := by
  apply HaarCrossedProduct.ext
  have hy : (haarDescentGroup P μ g⁻¹ y : G → V) =ᵐ[μ] fun t => c.E.act g⁻¹ (y ((g⁻¹)⁻¹*t)) :=
    haarDescentGroup_ae P μ g⁻¹ y
  calc
    c.E.haarL1Pairing μ (haarDescentGroup P μ g x) y =ᵐ[μ]
        c.E.haarPairing μ (fun t => c.E.act g (x (g⁻¹*t))) y :=
      (c.E.haarL1Pairing_ae μ _ _).trans (c.E.haarPairing_congr μ (haarDescentGroup_ae P μ g x) EventuallyEq.rfl)
    _ =ᵐ[μ] c.E.haarPairing μ x (fun t => c.E.act g⁻¹ (y (g*t))) :=
      ae_of_all _ (c.haarPairing_translate μ g x y)
    _ =ᵐ[μ] c.E.haarL1Pairing μ x (haarDescentGroup P μ g⁻¹ y) :=
      ((c.E.haarL1Pairing_ae μ _ _).trans (c.E.haarPairing_congr μ EventuallyEq.rfl
        (by simpa only [inv_inv] using hy))).symm

private def coefficientOperator (a : A) : c.E.hilbert.adjointable :=
  ⟨c.representation a, c.representation (star a), c.representation_star a⟩

omit [IsTopologicalGroup G] [SecondCountableTopology G] [R1Space G] [MeasurableSpace G]
    [BorelSpace G] [CStarRing A] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B]
    [SMulCommClass ℝ B B] [CompleteSpace B] [β.StronglyContinuous] [NormedSpace ℝ c.E.hilbert.V]
    [IsScalarTower ℝ 𝕜 c.E.hilbert.V] in
private theorem coefficientOperator_star (a : A) : star (c.coefficientOperator a) = c.coefficientOperator (star a) := by
  apply Subtype.ext
  exact (c.E.hilbert.isAdjoint_star (c.coefficientOperator a)).unique (c.representation_star a)

omit [R1Space G] [CStarRing A] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B] [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ 𝕜 c.E.hilbert.V] in
theorem haarDescentHomogeneous_pairing (g : G) (a : A) (x y : W) :
    c.E.haarL1Pairing μ ((haarDescentCovariant P μ).homogeneous g a x) y =
      c.E.haarL1Pairing μ x ((haarDescentCovariant P μ).homogeneous g⁻¹ (α g⁻¹ (star a)) y) := by
  let Q := haarDescentCovariant P μ
  change c.E.haarL1Pairing μ (c.E.haarL1Operator μ (c.coefficientOperator a) (haarDescentGroup P μ g x)) y = _
  rw [c.E.haarL1Operator_pairing, c.coefficientOperator_star, c.haarDescentGroup_pairing]
  apply congrArg (c.E.haarL1Pairing μ x)
  exact DFunLike.congr_fun (Q.covariant g⁻¹ (star a)) y

end LeftInvariant

section Integration

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ 𝕜 c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [SFinite μ]

local notation "V" => c.E.hilbert.V
local notation "W" => Lp V 1 μ
local notation "P" => c.toKasparovCycle.covariantRepresentation


variable [T2Space G] [LocallyCompactSpace G] [InnerRegular μ]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] [StarModule ℝ A] [α.StronglyContinuous] [α.PreservesStar]

omit [StarModule ℝ A] [α.PreservesStar] in
theorem haarDescentIntegrated_pairing (a : HaarCrossedProduct α μ) (x y : W) :
    c.E.haarL1Pairing μ (haarDescentIntegrated P μ a x) y =
      c.E.haarL1Pairing μ x (haarDescentIntegrated P μ (star a) y) := by
  let Q := haarDescentCovariant P μ
  let L := c.E.haarL1PairingLeftCLM μ y
  let R := c.E.haarL1PairingRightCLM μ x
  let : NormedSpace ℝ (HaarCrossedProduct β μ) := inferInstanceAs (NormedSpace ℝ (Lp B 1 μ))
  let : IsScalarTower ℝ 𝕜 (HaarCrossedProduct β μ) := inferInstanceAs (IsScalarTower ℝ 𝕜 (Lp B 1 μ))
  change L (∫ g, Q.homogeneous g (a g) x ∂μ) = R (∫ g, Q.homogeneous g ((star a : HaarCrossedProduct α μ) g) y ∂μ)
  rw [← L.integral_comp_commSL (fun r z => by simp only [starRingEnd_apply, star_smul, star_trivial])
    (Q.integrable_homogeneous_apply μ a.integrable x)]
  rw [← R.integral_comp_comm (Q.integrable_homogeneous_apply μ (star a).integrable y)]
  let F (g : G) := R (Q.homogeneous g (α g (star (a g⁻¹))) y)
  calc
    _ = ∫ g, F g⁻¹ ∂μ := by
      change (∫ g, c.E.haarL1Pairing μ (Q.homogeneous g (a g) x) y ∂μ) = _
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      have he := c.haarDescentHomogeneous_pairing μ g (a g) x y
      change _ = R (Q.homogeneous g⁻¹ (α g⁻¹ (star (a g))) y) at he
      simpa only [F, inv_inv] using he
    _ = ∫ g, R (Q.homogeneous g (starRepresentative α a g) y) ∂μ := by
      have h := integral_modular_smul_comp_inv μ (fun g => F g⁻¹)
      simp only [inv_inv] at h
      rw [← h]
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      change (modularCharacter g : ℝ) • R (Q.homogeneous g (α g (star (a g⁻¹))) y) =
        R (Q.homogeneous g (starRepresentative α a g) y)
      have hsmul (b : A) (r : ℝ) : Q.homogeneous g (r • b) y = r • Q.homogeneous g b y := by
        simp only [homogeneous, LinearMapClass.map_smul_of_tower Q.representation r b, smul_mul_assoc,
          _root_.smul_apply]
      rw [starRepresentative, hsmul, LinearMapClass.map_smul_of_tower]
    _ = _ := integral_congr_ae ((HaarCrossedProduct.coe_star α μ a).symm.mono fun g hg =>
      congrArg (fun b => R (Q.homogeneous g b y)) hg)

end Integration

end Bost.Analytic.ContinuousKasparovCycle
