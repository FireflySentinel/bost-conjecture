module

public import Bost.Criterion.GammaLift.Cycle
public import Bost.KK.Category

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK Analytic Statement Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] {Z : CocompactSubspace G S}
  {A : Obj.{u} ℂ G} (c : (Obj.unit : Obj.{u} ℂ G).Cycle A) (κ : Weight (Y := Z) μ)
  (hess : Essential c) (hsa : star c.operator = c.operator)

def liftClass : (spaceObj ℂ Z).Cycle (sectionObj (Y := Z) A) where
  toKasparovCycle := liftCycle μ c κ hess hsa
  continuous_domain := (spaceObj ℂ Z).continuous
  continuous_codomain := (sectionObj (Y := Z) A).continuous
  continuous_module :=
    have : c.E.StronglyContinuous := c.continuous_module
    sectionModule_continuous (Y := Z) c.E
  continuous_equivariance_defect f := by
    have h (g : G) : (liftModule (Z := Z) c).translateMap g (liftOperator μ c κ hess hsa).val =
        (liftOperator μ c κ hess hsa).val := by
      refine ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => ?_
      change c.E.act g (averaged μ c κ (g⁻¹ • y)
          (c.E.act g⁻¹ ((show C₀(Z, c.E.hilbert.V) from v) (g⁻¹⁻¹ • g⁻¹ • y)))) =
        averaged μ c κ y ((show C₀(Z, c.E.hilbert.V) from v) y)
      rw [inv_inv, smul_inv_smul, ← c.E.translateMap_apply, translateMap_averaged μ c κ hess]
    change Continuous fun g => ((liftModule (Z := Z) c).translateMap g
      (liftOperator μ c κ hess hsa).val - (liftOperator μ c κ hess hsa).val) *
        liftRepresentation c f
    simp only [h, sub_self, zero_mul]
    exact continuous_const

end Bost.Criterion.GammaLift
