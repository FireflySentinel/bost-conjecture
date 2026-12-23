module

public import Bost.Criterion.GammaLift.CentralAlgebra
public import Bost.KK.Descent.Factorization.CycleFactor

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK KK.Factorization Analytic Statement Criterion.Gamma Criterion.Universal

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X D : Obj.{u} ℂ G} {Y : Type w} [TopologicalSpace Y] [MulAction G Y]
  (θX : CentralAction X Y) (θ : CentralAction D Y)

local instance centralCycleCStar : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩
local instance centralCycleSourceCStar : Fact (IsCStar ℂ X.alg.carrier) := ⟨X.admissible.2.1⟩

def matrixOp (f : C₀(Y, ℂ)) (T : compact (Matrix2.E X)) : compact (Matrix2.E X) :=
  ⟨moduleCentral θX (Matrix2.E X).hilbert f * T.val,
    (Matrix2.E X).hilbert.adjointable_mul_mem_compact _ T.property⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem vectorOut_central (i : Fin 2) (f : C₀(Y, ℂ)) (z : (Matrix2.E X).hilbert.V) :
    Matrix2.vectorOut X i ((moduleCentral θX (Matrix2.E X).hilbert f).val z) =
      (θX.hom f).fst (Matrix2.vectorOut X i z) := by
  refine (dense_right_range (Matrix2.E X).hilbert).induction_on
    (p := fun z => Matrix2.vectorOut X i ((moduleCentral θX (Matrix2.E X).hilbert f).val z) =
      (θX.hom f).fst (Matrix2.vectorOut X i z)) z ?_ fun p => ?_
  · exact isClosed_eq ((Matrix2.vectorOut X i).continuous.comp
      (moduleCentral θX (Matrix2.E X).hilbert f).val.continuous)
      ((θX.hom f).fst.continuous.comp (Matrix2.vectorOut X i).continuous)
  · have h (d : X.alg.carrier) (x : (Matrix2.E X).hilbert.V) :
        Matrix2.vectorOut X i ((Matrix2.E X).hilbert.right d x) =
          Matrix2.vectorOut X i x * d := by
      rw [Matrix2.out_apply, Matrix2.out_apply]
      split_ifs <;> rfl
    rw [moduleCentral_right, h, h, multiplier_assoc _ (θX.central f)]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem entry_matrixOp (f : C₀(Y, ℂ)) (T : compact (Matrix2.E X)) (i j : Fin 2) :
    Matrix2.entry X (matrixOp θX f T) i j = (θX.hom f).fst (Matrix2.entry X T i j) := by
  apply Matrix2.selfLeft_injective X
  rw [Matrix2.selfLeft_entry]
  refine ContinuousLinearMap.ext fun b => ?_
  change Matrix2.vectorOut X i ((moduleCentral θX (Matrix2.E X).hilbert f).val
    (T.val.val (Matrix2.vectorIn X j b))) =
      (θX.hom f).fst (Matrix2.entry X T i j) * b
  rw [vectorOut_central, ← Matrix2.entryOp_apply, ← Matrix2.selfLeft_entry,
    ← multiplier_assoc']
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem matrixOp_matrixUnit (f : C₀(Y, ℂ)) (i : Fin 2) (a : X.alg.carrier) :
    matrixOp θX f (matrixUnit i i a) = matrixUnit i i ((θX.hom f).fst a) := by
  refine Matrix2.entry_ext X fun m n => ?_
  rw [entry_matrixOp, entry_matrixUnit, entry_matrixUnit]
  split_ifs
  · rfl
  · exact map_zero _

end Bost.Criterion.GammaLift
