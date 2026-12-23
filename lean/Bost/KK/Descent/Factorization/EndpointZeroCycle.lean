module

public import Bost.KK.Descent.Factorization.ComparisonEndpointRep

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar _root_.Bost.KK.Group TripleModule


universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "Q" => (1-evenProjection c)
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance endpointZeroCycleCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance endpointZeroCycleRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _

set_option backward.isDefEq.respectTransparency false

def zeroOpCycle (A : Obj.{u} 𝕜 G) : A.Cycle Y :=
  letI : c.E.StronglyContinuous := c.continuous_module
  compactRepContinuous c.E c.countablyGenerated 0 (fun _=>by simp) (fun g _=>Subtype.ext (map_zero (c.E.translateMap g)))
    (fun _=>(M).compactOperators.zero_mem)

def zeroGradCycle : X.Cycle Y where
  toKasparovCycle := { (zeroOpCycle c X).toKasparovCycle with
    grading := c.grading
    grading_star := c.grading_star
    grading_square := c.grading_square
    grading_equivariant := c.grading_equivariant
    representation_even _ := by change _ * 0 = 0 * _; rw [mul_zero,zero_mul]
    operator_odd := by change c.grading*0= -(0*c.grading); rw [mul_zero,zero_mul,neg_zero] }
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := c.continuous_module
  continuous_equivariance_defect := (zeroOpCycle c X).continuous_equivariance_defect

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem zeroRep_degenerate {A : Obj.{u} 𝕜 G} (d : A.Cycle Y)
    (h : ∀ a, d.representation a=0) : d.toKasparovCycle.Degenerate := by
  refine ⟨fun a => ?_,fun a => ?_,fun a => ?_,fun g a => ?_⟩
  · rw [show d.toKasparovCycle.representation a=0 from h a,mul_zero,zero_mul]
  · rw [show d.toKasparovCycle.representation a=0 from h a,mul_zero]
  · rw [show d.toKasparovCycle.representation a=0 from h a,mul_zero]
  · rw [show d.toKasparovCycle.representation a=0 from h a,mul_zero]

theorem zeroOpCycle_class (A : Obj.{u} 𝕜 G) : cls (zeroOpCycle c A)=0 :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨degenerateHomotopy _ (zeroRep_degenerate _ (fun _ => rfl))⟩)

theorem zeroGradCycle_class : cls (zeroGradCycle c)=0 :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨degenerateHomotopy _ (zeroRep_degenerate _ (fun _ => rfl))⟩)

end Bost.KK.Factorization
