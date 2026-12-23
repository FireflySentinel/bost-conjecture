module

public import Bost.KK.Bott11.ProductAmp
public import Bost.KK.Bott11.ProductAlpha

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace Set
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := ℝ) (B := B₀)
local notation "H" => Plane.HS ℝ
local notation "K" => Osc.HZ
local notation "N" => HilbertTensor.hilb M H
local notation "P" => HilbertTensor.hilb M K
local notation "W" => C₀(Plane.Euc, B₀)

local instance productRhoFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance productRhoStarN : StarRing (N).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable N

local instance productRhoStarP : StarRing (P).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable P

attribute [local irreducible] rho flipOp diracValue

theorem mixedAmp_rho_compact (D : H →L[ℝ] K)
    (hD : ∀ φ : C₀(Plane.Euc, ℝ), IsCompactOperator (D.comp (Plane.rep ℝ φ.toBCF))) (h : W) :
    (mixedAmp H K B₀ M D).comp (rho X h) ∈ (N).mixedCompactOperators (P) := by
  let R := compL ℝ (N).V (N).V (P).V (mixedAmp H K B₀ M D)
  refine rho_induction X (fun h => (mixedAmp H K B₀ M D).comp (rho X h) ∈
    (N).mixedCompactOperators (P)) ?_ ?_ ?_ h
  · exact (Submodule.isClosed_topologicalClosure _).preimage (R.continuous.comp (continuous_rho X))
  · intro f g hf hg
    rw [rho_add, comp_add]
    exact add_mem hf hg
  · intro φ b
    have e : (mixedAmp H K B₀ M D).comp (rho X (scalarCoefficientSection φ b)) =
        (mixedAmp H K B₀ M (D.comp (Plane.rep ℝ φ.toBCF))).comp (leftCoeff X b) := by
      apply mixedAmp_ext H K B₀ M
      intro v n
      rw [comp_apply, rho_section_tmul, comp_apply, leftCoeff_tmul, mixedAmp_tmul, mixedAmp_tmul,
        comp_apply]
    rw [e, leftCoeff]
    exact mixedAmpCoeffAmpCompact H K B₀ M _ (hD φ) _
      (selfLeft_mem_compact (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 b))

end Bost.KK.Bott11
