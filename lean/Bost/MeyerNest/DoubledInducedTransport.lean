module

public import Bost.MeyerNest.DoubledInducedRow

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty

namespace Bost.LieQuotient.SymmetricModel

open Bost.Analytic Bost.KK Bost.LocallyCompact Bost.Lafforgue Bost.Lafforgue.Dirac

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] (M : SymmetricModel H)

local notation "S" => M.rangeSymGroup
local notation "V" => Lafforgue.SymGroup.V S
local notation "D" => Lafforgue.SymGroup.V (Lafforgue.SymGroup.doubled S)
local notation "C" => Lafforgue.SymGroup.chart (Lafforgue.SymGroup.doubled S)
local notation "q" => M.toChartGroup
local notation "p" => MonoidHom.comp (Lafforgue.SymGroup.doubledDiagonal S) q
local notation "B" => CliffordFibre D
local notation "F" => C0Fib V B

attribute [local instance] doubledInducedAction doubledInducedContinuous doubledInducedFibre
  doubledInducedFibreCountable doubledInducedKclosed doubledInducedKlocallyCompact

def doubledSectionTransport : SectionTransport H V F where
  transport := M.doubledRowHom
  transport_one x b := by
    refine ZeroAtInftyContinuousMap.ext fun y => (M.doubledRow_apply 1 x b y).trans ?_
    have h1 : p (1:H) = 1 := map_one _
    have h2 : (1:H)⁻¹ • y = y := by rw [inv_one,one_smul]
    exact (congrArg₂ (fun k z => (C).cliffordTransport k (M.coordinates (x,y)) (b z)) h1 h2).trans
      ((C).cliffordTransport_one (M.coordinates (x,y)) (b y))
  transport_mul g h x b := by
    refine ZeroAtInftyContinuousMap.ext fun y => (M.doubledRow_apply (g*h) x b y).trans ?_
    refine Eq.trans ?_ (((M.doubledRow_apply g x (M.doubledRow h (g⁻¹ • x) b) y).trans
      (congrArg ((C).cliffordTransport (p g) (M.coordinates (x,y)))
        (M.doubledRow_apply h (g⁻¹ • x) b (g⁻¹ • y)))).symm)
    have h1 : p (g*h) = p g * p h := map_mul _ _ _
    have h2 : (p g)⁻¹ • M.coordinates (x,y) = M.coordinates (g⁻¹ • x,g⁻¹ • y) := by
      have h3 : (p g)⁻¹ = p g⁻¹ := (map_inv _ _).symm
      rw [h3]
      exact M.coordinates_smul g⁻¹ x y
    have h4 : (g*h)⁻¹ • y = h⁻¹ • g⁻¹ • y := by rw [mul_inv_rev,mul_smul]
    refine (congrArg₂ (fun k z => (C).cliffordTransport k (M.coordinates (x,y)) (b z)) h1 h4).trans ?_
    exact ((C).cliffordTransport_mul (p g) (p h) (M.coordinates (x,y)) (b (h⁻¹ • g⁻¹ • y))).trans
      (congrArg (fun c => (C).cliffordTransport (p g) (M.coordinates (x,y))
        ((C).cliffordTransport (p h) c (b (h⁻¹ • g⁻¹ • y)))) h2)
  transport_norm := M.doubledRow_norm
  continuous_transport := by
    have h := continuous_c0Fib_uncurry (X := V) (Y := B) (fun t : H × V => M.doubledRowHom t.1 t.2)
      (fun t => M.doubledRowHom_isometry t.1 t.2) M.continuous_doubledRow
    with_reducible exact h

attribute [local irreducible] doubledRowHom

end Bost.LieQuotient.SymmetricModel
