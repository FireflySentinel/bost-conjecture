module

public import Bost.Criterion.Haar.CompactGreenJulgDescent
public import Bost.Criterion.Haar.CompactGreenJulgRepresentation

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact MeasureTheory MeasureTheory.Measure Filter

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
  (c : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β)
  [c.E.StronglyContinuous]

local instance greenCutoffActionTrivial : (IsometricAction.trivial : IsometricAction ℂ G ℂ).StronglyContinuous :=
  ⟨fun _ => continuous_const⟩
local instance greenCutoffActionTrivialStar : (IsometricAction.trivial : IsometricAction ℂ G ℂ).PreservesStar :=
  ⟨fun _ _ => rfl⟩
local instance greenCutoffActionReal : NormedSpace ℝ c.E.hilbert.V :=
  NormedSpace.restrictScalars ℝ ℂ c.E.hilbert.V
local instance greenCutoffActionTower : IsScalarTower ℝ ℂ c.E.hilbert.V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "τ" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)

def greenHaarScalarCutoff : HaarCrossedProduct τ μ :=
  compactHaarClass τ μ (ContinuousMap.const G 1)

omit [T2Space G] [LocallyCompactSpace G] in
theorem greenHaarScalarCutoff_idempotent :
    greenHaarScalarCutoff (G := G) μ * greenHaarScalarCutoff μ = greenHaarScalarCutoff μ := by
  rw [greenHaarScalarCutoff,← compactHaarClass_mul]
  apply congrArg (compactHaarClass τ μ)
  apply ContinuousMap.ext
  intro g
  change (∫ k : G, (1 : ℂ) * τ k 1 ∂μ) = 1
  simp [show ∀ k : G, τ k (1 : ℂ) = 1 from fun _ => rfl]

theorem greenHaarScalarCutoff_star [InnerRegular μ] :
    star (greenHaarScalarCutoff (G := G) μ) = greenHaarScalarCutoff μ := by
  rw [greenHaarScalarCutoff,← greenCoeffStar_class]
  apply congrArg (compactHaarClass τ μ)
  apply ContinuousMap.ext
  intro g
  change τ g (star (1 : ℂ)) = 1
  rw [star_one]
  rfl

def greenCutoffAverage (x : Lp c.E.hilbert.V 1 μ) : c.E.hilbert.V :=
  ∫ h, c.representation (1 : ℂ) (c.E.act h⁻¹ (x h)) ∂μ

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [PartialOrder B] [StarOrderedRing B]
  [β.StronglyContinuous] [β.PreservesStar] [c.E.StronglyContinuous] in
theorem greenCutoffRepresentation_commutes (g : G) (x : c.E.hilbert.V) :
    c.representation (1 : ℂ) (c.E.act g x) = c.E.act g (c.representation (1 : ℂ) x) := by
  have h := DFunLike.congr_fun (c.representation_equivariant g (1 : ℂ)) (c.E.act g x)
  rw [show τ g (1 : ℂ) = 1 from rfl] at h
  simpa only [c.E.translateMap_apply,← c.E.act_mul,inv_mul_cancel,c.E.act_one] using h.symm

omit [PartialOrder B] [StarOrderedRing B] [β.StronglyContinuous] [β.PreservesStar]
  [IsHaarMeasure μ] [IsProbabilityMeasure μ] in
theorem greenCutoffAverage_integrable (x : Lp c.E.hilbert.V 1 μ) :
    Integrable (fun h => c.representation (1 : ℂ) (c.E.act h⁻¹ (x h))) μ := by
  let v := fun h : G => c.E.act h⁻¹ (x h)
  have hx := L1.integrable_coeFn x
  have hv : Integrable v μ := hx.norm.mono'
    (c.E.continuous_act.comp_aestronglyMeasurable
      (measurable_inv.aestronglyMeasurable.prodMk hx.aestronglyMeasurable))
    (ae_of_all _ fun h => ((c.E.act h⁻¹).norm_map (x h)).le)
  exact ((c.representation (1 : ℂ)).restrictScalars ℝ).integrable_comp hv

omit [PartialOrder B] [StarOrderedRing B] [β.StronglyContinuous] [β.PreservesStar] in
theorem greenCutoffLeft_value (x : Lp c.E.hilbert.V 1 μ) (t : G) :
    (∫ g, c.representation (1 : ℂ) (c.E.act g (x (g⁻¹*t))) ∂μ) =
      c.E.act t (greenCutoffAverage μ c x) := by
  let : IsInvInvariant μ := compactHaarProbability_isInvInvariant μ
  let f := fun g : G => c.representation (1 : ℂ) (c.E.act g (x (g⁻¹*t)))
  let L := (c.E.act t).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  let k := fun h : G => c.representation (1 : ℂ) (c.E.act h⁻¹ (x h))
  change (∫ g, f g ∂μ) = L (∫ h, k h ∂μ)
  rw [← L.integral_comp_comm (greenCutoffAverage_integrable μ c x)]
  refine (integral_mul_left_eq_self (μ := μ) f t).symm.trans
    ((integral_inv_eq_self (fun g => f (t*g)) μ).symm.trans ?_)
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change c.representation (1 : ℂ) (c.E.act (t*g⁻¹) (x ((t*g⁻¹)⁻¹*t))) =
    c.E.act t (c.representation (1 : ℂ) (c.E.act g⁻¹ (x g)))
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one,c.E.act_mul,
    greenCutoffRepresentation_commutes]

theorem greenCutoffL1Left (x : Lp c.E.hilbert.V 1 μ) :
    c.haarL1Left μ (greenHaarScalarCutoff (G := G) μ) x =
      greenFixedL1Vector β μ c.E (greenCutoffAverage μ c x) := by
  apply Lp.ext
  refine (c.haarL1Left_ae μ _ _).trans ?_
  filter_upwards [greenFixedL1Vector_ae β μ c.E (greenCutoffAverage μ c x)] with t ht
  rw [ht]
  change (∫ g, c.representation ((greenHaarScalarCutoff μ) g)
    (c.E.act g (x (g⁻¹*t))) ∂μ) = c.E.act t (greenCutoffAverage μ c x)
  refine (integral_congr_ae ?_).trans (greenCutoffLeft_value μ c x t)
  filter_upwards [compactHaarClass_ae τ μ (ContinuousMap.const G 1)] with g hg
  exact congrArg (fun a => c.representation a (c.E.act g (x (g⁻¹*t)))) hg

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [PartialOrder B] [StarOrderedRing B]
  [β.StronglyContinuous] [β.PreservesStar] [c.E.StronglyContinuous] in
theorem greenScalarRep_idempotent :
    c.representation (1 : ℂ) * c.representation 1 = c.representation 1 := by
  rw [← map_mul,one_mul]

omit [IsHaarMeasure μ] [IsProbabilityMeasure μ] [PartialOrder B] [StarOrderedRing B]
  [β.StronglyContinuous] [β.PreservesStar] in
theorem greenCutoffAverage_fixed (x : Lp c.E.hilbert.V 1 μ) :
    c.representation (1 : ℂ) (greenCutoffAverage μ c x) = greenCutoffAverage μ c x := by
  let p := (c.representation (1 : ℂ)).restrictScalars ℝ
  change p (∫ h, c.representation (1 : ℂ) (c.E.act h⁻¹ (x h)) ∂μ) = _
  rw [← p.integral_comp_comm (greenCutoffAverage_integrable μ c x)]
  apply integral_congr_ae
  apply ae_of_all
  intro h
  exact DFunLike.congr_fun (greenScalarRep_idempotent c) (c.E.act h⁻¹ (x h))

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [PartialOrder B]
  [StarOrderedRing B] [β.StronglyContinuous] [β.PreservesStar] [IsHaarMeasure μ] in
theorem greenCutoffAverage_fixedSection (x : c.E.hilbert.V) :
    greenCutoffAverage μ c (greenFixedL1Vector β μ c.E x) = c.representation (1 : ℂ) x := by
  have h : (fun g => c.representation (1 : ℂ) (c.E.act g⁻¹ (greenFixedL1Vector β μ c.E x g))) =ᵐ[μ]
      fun _ => c.representation (1 : ℂ) x := by
    filter_upwards [greenFixedL1Vector_ae β μ c.E x] with g hg
    rw [hg,greenFixedSection_apply,← c.E.act_mul,inv_mul_cancel,c.E.act_one]
  exact (integral_congr_ae h).trans (by simp)

end Bost.Criterion.Haar
