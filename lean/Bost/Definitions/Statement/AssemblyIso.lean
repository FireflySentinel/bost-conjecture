module

public import Definitions.Statement.Assembly
public import Definitions.BottInst

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Bost.Statement

universe u v

structure CycleDirectSum {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    {B C : GAlgebra.{u} 𝕜 G} (x y z : GAlgebra.Cycle.{u,v,u} B C) where
  coord : z.E.hilbert.V ≃L[𝕜] x.E.hilbert.V × y.E.hilbert.V
  right (a : C.carrier) (v : z.E.hilbert.V) :
    coord (z.E.hilbert.right a v) =
      (x.E.hilbert.right a (coord v).1, y.E.hilbert.right a (coord v).2)
  inner (v w : z.E.hilbert.V) :
    z.E.hilbert.inner v w = x.E.hilbert.inner (coord v).1 (coord w).1 +
      y.E.hilbert.inner (coord v).2 (coord w).2
  action (g : G) (v : z.E.hilbert.V) :
    coord (z.E.act g v) = (x.E.act g (coord v).1, y.E.act g (coord v).2)
  grading (v : z.E.hilbert.V) :
    coord (z.grading.val v) = (x.grading.val (coord v).1, y.grading.val (coord v).2)
  representation (a : B.carrier) (v : z.E.hilbert.V) :
    coord (z.representation a v) =
      (x.representation a (coord v).1, y.representation a (coord v).2)
  operator (v : z.E.hilbert.V) :
    coord (z.operator.val v) = (x.operator.val (coord v).1, y.operator.val (coord v).2)

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

def IsAdditiveIso {M N : Type*} [Add M] [Add N] (f : M → N) : Prop :=
  ∃ e : M ≃+ N, e.toEquiv.toFun = f

def IsAssemblyIsoAt {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [T2Space X] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous] (j : ℤ)
    [Add (Ktop.{u,v,u} 𝕜 X A j)] : Prop :=
  ∃ m : Ktop.{u,v,u} 𝕜 X A j → Analytic.NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j,
    IsAdditiveIso m ∧ ∀ F : Descent.{u,v} 𝕜 μ, IsDescent μ F →
      IsAssembly.{u,v} (𝕜 := 𝕜) (X := X) μ A j F m

def AssemblyIso : Prop :=
  ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G],
    EGModelExists.{u} G ∧
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (X : Type u) [TopologicalSpace X] [MulAction G X]
      [ContinuousSMul G X] [ProperSMul G X] [T2Space X] [LocallyCompactSpace X]
      [SecondCountableTopology X], IsEGModel G X →
    ∀ (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous], A.action.PreservesStar →
      IsCStar 𝕜 A.carrier → ∀ j : ℤ,
      (∃ F : Descent.{u,v} 𝕜 μ, IsDescent μ F) ∧
      ∃ law : AddCommGroup (Ktop.{u,v,u} 𝕜 X A j),
        let _ := law
        (∀ (Y : CocompactSubspace G X)
          (x y : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 Y) (A.susp (degreeDim 𝕜 j))),
          ∃ z, Nonempty (CycleDirectSum x y z) ∧
            Ktop.mk 𝕜 X A j Y z = Ktop.mk 𝕜 X A j Y x + Ktop.mk 𝕜 X A j Y y) ∧
        IsAssemblyIsoAt 𝕜 (X := X) μ A j

end Bost.Statement
