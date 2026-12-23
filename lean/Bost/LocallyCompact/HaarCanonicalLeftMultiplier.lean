module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarCanonicalDescentFormulas
public import Bost.LocallyCompact.HaarCanonicalAdjointableDescentHom
public import Bost.LocallyCompact.HaarCoefficientApproximateUnit

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact EquivariantHilbertModule

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (hF : Continuous fun g : G => c.E.translate g c.operator)

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


local notation "E" => c.E
local notation "M" => haarCanonicalRectangularModule c.E μ
local notation "J" => haarCanonicalRectangularVector c.E μ
local notation "V" => c.E.hilbert.V
local notation "d" => c.haarUniversalOrdinaryKasparovCycle μ hF

def leftNormContinuousCoefficient (a : A) : (E).NormContinuousEndomorphismAlgebra :=
  (E).mkNormContinuousEndomorphism (c.toKasparovCycle.leftAdjointableCoefficient a)
    (c.toKasparovCycle.leftAdjointableCoefficient_continuous a)

def haarCanonicalLeftMultiplier (a : A) : (M).adjointable :=
  (E).haarCanonicalAdjointableDescentHom μ (c.leftNormContinuousCoefficient a)

theorem haarL1Left_leftMultiplier (a : A) (f : HaarCrossedProduct α μ) (x : Lp V 1 μ) :
    (c.representation a).compLpL 1 μ (c.haarL1Left μ f x) =
      c.haarL1Left μ (leftMultiplierL1 μ (ContinuousLinearMap.mul ℂ A a) f) x := by
  let L := c.representation a
  let k := leftMultiplierL1 μ (ContinuousLinearMap.mul ℂ A a) f
  have hk : (k : G → A)=ᵐ[μ] fun g => a*f g := HaarCrossedProduct.coe_ofIntegrable _ _
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (c.haarL1Left μ f x),c.haarL1Left_ae μ f x,
    c.haarL1Left_ae μ k x,(c.integrable_haarLeftKernel μ f.integrable (L1.integrable_coeFn x)).prod_left_ae]
    with t hL ht ht' hInt
  change L.compLpL 1 μ (c.haarL1Left μ f x) t = c.haarL1Left μ k x t
  rw [hL,ht,ht',← L.integral_comp_comm hInt]
  apply integral_congr_ae
  filter_upwards [hk] with g hg
  change c.representation a (c.representation (f g) ((E).act g (x (g⁻¹*t)))) =
    c.representation (k g) ((E).act g (x (g⁻¹*t)))
  rw [hg,map_mul]
  rfl

theorem haarCanonicalLeftMultiplier_mul_representation (a : A) (f : HaarCrossedProduct α μ) :
    (c.haarCanonicalLeftMultiplier μ a).val * (d).representation (universalRegularHaarComparison α μ f) =
      (d).representation (universalRegularHaarComparison α μ
        (leftMultiplierL1 μ (ContinuousLinearMap.mul ℂ A a) f)) := by
  let b := universalRegularHaarComparison α μ f
  let k := leftMultiplierL1 μ (ContinuousLinearMap.mul ℂ A a) f
  let q := universalRegularHaarComparison α μ k
  let L := c.haarCanonicalLeftMultiplier μ a
  apply ContinuousLinearMap.ext
  intro x
  change L.val ((d).representation b x) = (d).representation q x
  refine ((E).denseRange_haarCanonicalRectangularVector μ).induction_on x
    (isClosed_eq (L.val.continuous.comp ((d).representation b).continuous) ((d).representation q).continuous) ?_
  intro v
  rw [show (d).representation b ((J) v) = (J) (c.haarL1Left μ f v) from
      c.haarUniversalOrdinaryKasparovCycle_representation_haar μ hF f v,
    show (d).representation q ((J) v) = (J) (c.haarL1Left μ k v) from
      c.haarUniversalOrdinaryKasparovCycle_representation_haar μ hF k v]
  change ((E).haarCanonicalAdjointableDescentHom μ (c.leftNormContinuousCoefficient a)).val
    ((J) (c.haarL1Left μ f v)) = _
  rw [leftNormContinuousCoefficient,(E).haarCanonicalAdjointableDescentHom_apply,
    (E).haarCanonicalDescendedAdjointable_apply_haar]
  exact congrArg (J) (c.haarL1Left_leftMultiplier μ a f v)

theorem tendsto_haarCanonicalLeftMultiplier_mul_representation (f : HaarCrossedProduct α μ) :
    Tendsto (fun a : A => (c.haarCanonicalLeftMultiplier μ a).val *
      (d).representation (universalRegularHaarComparison α μ f)) (CStarAlgebra.approximateUnit A)
      (nhds ((d).representation (universalRegularHaarComparison α μ f))) := by
  have hRegular : Continuous (universalRegularHaarComparison α μ) := AddMonoidHomClass.continuous_of_bound
    (universalRegularHaarComparison α μ) 1 (fun f => by
      simpa only [one_mul] using norm_universalRegularHaarComparison_le α μ f)
  have hRep : Continuous (d).representation := AddMonoidHomClass.continuous_of_bound (d).representation 1
    (fun b => ((d).representation_bound b).trans_eq (one_mul _).symm)
  refine ((hRep.comp hRegular).continuousAt.tendsto.comp (tendsto_haarCoefficientLeftApproximateUnit μ f)).congr' ?_
  exact Eventually.of_forall fun a => (c.haarCanonicalLeftMultiplier_mul_representation μ hF a f).symm

end Bost.Analytic.ContinuousKasparovCycle
