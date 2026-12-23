module

public import Bost.MeyerNest.DoubledInducedTransport
public import Bost.MeyerNest.KKCone.Basic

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

local notation "T" => M.doubledSectionTransport
local notation "e" => M.homogeneousChart
local notation "he" => M.homogeneousChart_smul
local notation "qCl" => Lafforgue.SymGroup.doubledCliffordObject S q M.continuous_toChartGroup

def doubledStabilizerObject : Obj.{0} ℂ M.Ktilde :=
  actionObject ((T).stabilizerAction M.Ktilde e he)

def curriedDoubledHom : EquivHom (qCl) (actionObject (T).action) where
  toHom :=
    { toFun := fun f => BottCube.curryC0 ((show C₀(D,B) from f).comp M.coordinates.toCocompactMap)
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }
  equivariant g f := by
    refine ZeroAtInftyContinuousMap.ext fun x => ZeroAtInftyContinuousMap.ext fun y => ?_
    refine Eq.trans ?_ (M.doubledRow_apply g x
      ((BottCube.curryC0 ((show C₀(D,B) from f).comp M.coordinates.toCocompactMap)) (g⁻¹ • x)) y).symm
    have h : (p g)⁻¹ • M.coordinates (x,y) = M.coordinates (g⁻¹ • x,g⁻¹ • y) := by
      have h' : (p g)⁻¹ = p g⁻¹ := (map_inv _ _).symm
      rw [h']
      exact M.coordinates_smul g⁻¹ x y
    exact congrArg (fun z => (C).cliffordTransport (p g) (M.coordinates (x,y)) ((show C₀(D,B) from f) z)) h

omit [T2Space H] [SecondCountableTopology H] in
theorem curriedDoubledHom_bijective : Function.Bijective M.curriedDoubledHom.toHom := by
  have h : Function.Bijective (fun f : C₀(D,B) => f.comp M.coordinates.toCocompactMap) := by
    have hl : Function.LeftInverse (fun f : C₀(V × V,B) => f.comp M.coordinates.symm.toCocompactMap)
        (fun f : C₀(D,B) => f.comp M.coordinates.toCocompactMap) :=
      fun f => ZeroAtInftyContinuousMap.ext fun x => congrArg f (M.coordinates.apply_symm_apply x)
    have hr : Function.RightInverse (fun f : C₀(V × V,B) => f.comp M.coordinates.symm.toCocompactMap)
        (fun f : C₀(D,B) => f.comp M.coordinates.toCocompactMap) :=
      fun f => ZeroAtInftyContinuousMap.ext fun x => congrArg f (M.coordinates.symm_apply_apply x)
    exact ⟨hl.injective,hr.surjective⟩
  exact (BottCube.curryEquiv : C₀(V × V,B) ≃ₗᵢ[ℂ] C₀(V,F)).bijective.comp h

def doubledCliffordInductionIso : (qCl) ≅ M.doubledStabilizerObject.ind M.Ktilde := by
  let f : EquivHom (actionObject (T).action) (M.doubledStabilizerObject.ind M.Ktilde) :=
    ⟨(T).inducedTransportHom M.Ktilde e he,(T).inducedTransportHom_equivariant M.Ktilde e he⟩
  exact (MeyerNest.KKCone.isoOfBijective M.curriedDoubledHom M.curriedDoubledHom_bijective).trans
    (MeyerNest.KKCone.isoOfBijective f ((T).inducedTransportEquiv M.Ktilde e he).bijective)

end Bost.LieQuotient.SymmetricModel
