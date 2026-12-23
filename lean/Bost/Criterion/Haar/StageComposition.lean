module

public import Bost.Criterion.Haar.StageFactor
public import Bost.KK.Gluing.Embedding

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

namespace Arrow

variable (g : EquivHom Y Z) (f : Arrow Z A) {x : X.Cycle Y} {z : X.Cycle Z}
    {a : GAlgebra.Cycle.{u,v,u} X.alg A}

def precomp : Arrow Y A where
  hom := f.hom.comp g.toHom
  eqv k b := by
    change f.hom (g.toHom (Y.alg.action k b)) = A.action k (f.hom (g.toHom b))
    rw [g.equivariant,f.eqv]

variable {g f}

omit [SecondCountableTopology G] [A.action.StronglyContinuous] [A.action.PreservesStar]
  [Fact (IsCStar 𝕜 A.carrier)] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem full_comp (F : Gluing.CycleMap g x z) (h : F.Full) (w : Push z f a) :
    Dense (Submodule.span 𝕜 (range fun p : x.E.hilbert.V × A.carrier =>
      w.T (F.map p.1) p.2) : Set a.E.hilbert.V) := by
  let R := (Submodule.span 𝕜 (range fun p : x.E.hilbert.V × A.carrier =>
      w.T (F.map p.1) p.2)).topologicalClosure
  have hR : IsClosed (R : Set a.E.hilbert.V) := Submodule.isClosed_topologicalClosure _
  intro u
  change u ∈ R
  apply Amplify.mem_of_dense w.dense R hR
  intro v b
  exact Amplify.mem_of_dense (F.witness h).dense
    (R.comap (w.T.flip b).toLinearMap) (hR.preimage (w.T.flip b).continuous)
    (fun e d => by
      change w.T (z.E.hilbert.right d (F.map e)) b ∈ R
      rw [Amplify.T_balanced w.inner w.dense]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(e,f.hom d * b),rfl⟩)) v

def Push.compMap (F : Gluing.CycleMap g x z) (h : F.Full) (w : Push z f a) :
    Push x (f.precomp g) a where
  T := w.T.comp F.map
  inner e e' b b' := by
    simp only [ContinuousLinearMap.comp_apply,w.inner,F.inner]
    rfl
  right e b b' := w.right (F.map e) b b'
  dense := full_comp F h w
  rep c e b := by simp only [ContinuousLinearMap.comp_apply,w.rep,F.rep]
  grading e b := by simp only [ContinuousLinearMap.comp_apply,w.grading,F.grading]
  act k e b := by simp only [ContinuousLinearMap.comp_apply,w.act,F.action]
  operator e b := by simp only [ContinuousLinearMap.comp_apply,w.operator,F.operator]

def Push.comp (v : KasparovCycle.PushWitness x.toKasparovCycle g.toHom z.toKasparovCycle)
    (w : Push z f a) : Push x (f.precomp g) a :=
  Push.compMap (Gluing.ofWitness v) (Gluing.ofWitness_full v) w

end Arrow

end Stages
end Bost.Criterion.Haar
