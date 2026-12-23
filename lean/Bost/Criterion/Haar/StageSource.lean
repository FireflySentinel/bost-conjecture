module

public import Bost.Criterion.Haar.StageFactor
public import Bost.Criterion.Haar.Pullback

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open TopologicalSpace Topology Filter Set
open scoped ZeroAtInfty


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] {A : GAlgebra.{u} 𝕜 G}
  [A.action.StronglyContinuous] [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)]

namespace Stages


variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
   {X Y Z : Obj.{u} 𝕜 G}

open SeparableCoefficientStage

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem source (a : GAlgebra.Cycle.{u,v,u} X.alg A) :
    ∃ (D : SeparableCoefficientStage A.action) (x : X.Cycle (obj D)),
      Nonempty (Arrow.Push x (inclusion D) a) := by
  let L := a.generators
  let D := hull A.action L.values L.countable_values.isSeparable
  obtain ⟨r⟩ := L.exists_restriction D.algebra D.closed D.invariant
    (subset_hull A.action L.countable_values.isSeparable)
  let x : X.Cycle (obj D) :=
    r.cycle (δ := restrictCoefficients A.action D.invariant) (fun _ _ => rfl)
  have h : L.W ⊆ (r.data.V : Set a.E.hilbert.V) := by
    rw [r.span_eq]
    exact (a.E.hilbert.subset_coefficientVectors D.algebra L.W).trans
      (a.E.hilbert.subset_closedVectorSpan _)
  refine ⟨D,x,⟨{ T := restrictCreation r.data
                 inner := ?_
                 right := fun e b b' => a.E.hilbert.right_mul b b' e.val
                 dense := ?_
                 rep := fun c e b => (a.representation_star c).rightLinear e.val b
                 grading := fun e b => (a.E.hilbert.isAdjoint_star a.grading).rightLinear e.val b
                 act := fun g e b => a.E.act_right g e.val b
                 operator := fun e b => (a.E.hilbert.isAdjoint_star a.operator).rightLinear e.val b }⟩⟩
  · intro e e' b b'
    change a.E.hilbert.inner (a.E.hilbert.right b e.val) (a.E.hilbert.right b' e'.val) =
      star b * (a.E.hilbert.inner e.val e'.val * b')
    rw [a.E.hilbert.inner_right_left,a.E.hilbert.inner_right]
  · apply L.dense.mono
    apply Submodule.span_mono
    rintro _ ⟨⟨e,b⟩,rfl⟩
    exact ⟨(⟨e.val,h e.property⟩,b),rfl⟩

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
  {V W : CocompactSubspace G S}

def Arrow.Push.restrict {x : (spaceObj 𝕜 V).Cycle Y} {f : Arrow Y A}
    {a : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 V) A} (w : Arrow.Push x f a) (h : V ≤ W) :
    Arrow.Push (X := spaceObj 𝕜 W) (restrictCycle h x) f (restrictCycle h a) where
  T := w.T
  inner := w.inner
  right := w.right
  dense := w.dense
  rep c := w.rep (restrictHom h c)
  grading := w.grading
  act := w.act
  operator := w.operator

end Stages
end Bost.Criterion.Haar
