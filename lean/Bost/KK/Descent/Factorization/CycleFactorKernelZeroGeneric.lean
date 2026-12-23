module

public import Bost.KK.Descent.Factorization.ComparisonPerturbation
public import Bost.KK.Descent.Factorization.CycleFactorKernelPullback

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement KK.Group

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option backward.isDefEq.respectTransparency false

section General

variable {A B : Obj.{u} 𝕜 G} (d : A.Cycle B)
  (hd : ∀ a : A.alg.carrier, d.representation a∈d.E.hilbert.compactOperators)

local instance kernelZeroGenericCStar : Fact (IsCStar 𝕜 B.alg.carrier) := ⟨B.admissible.2.1⟩

private theorem neg_odd_ring {R : Type*} [Ring R] (g f : R) (h : g*f= -(f*g)) :
    g*(-f)= -((-f)*g) := by
  calc
    _ = -(g*f) := mul_neg g f
    _ = f*g := by rw [h,neg_neg]
    _ = _ := by rw [neg_mul,neg_neg]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem compactCycle_neg_odd :
    d.grading*(-d.operator)= -((-d.operator)*d.grading) :=
  neg_odd_ring d.grading d.operator d.operator_odd

def zeroCompactCycle : A.Cycle B :=
  localPerturbationCycle d (-d.operator) (compactCycle_neg_odd d)
    (fun a => d.E.hilbert.mul_adjointable_mem_compact (-d.operator) (hd a))
    (fun a => d.E.hilbert.adjointable_mul_mem_compact (-d.operator) (hd a))

theorem zeroCompactCycle_class : cls d=cls (zeroCompactCycle d hd) :=
  localPerturbation_class d (-d.operator) (compactCycle_neg_odd d)
    (fun a => d.E.hilbert.mul_adjointable_mem_compact (-d.operator) (hd a))
    (fun a => d.E.hilbert.adjointable_mul_mem_compact (-d.operator) (hd a))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem zeroCompactCycle_op : (zeroCompactCycle d hd).operator=0 := by
  change d.operator+(-d.operator)=_
  exact add_neg_cancel _

end General
end Bost.KK.Factorization
