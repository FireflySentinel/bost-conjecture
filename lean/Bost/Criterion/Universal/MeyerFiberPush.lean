module

public import Bost.KK.Descent.Push
public import Bost.KK.HomomorphismHomotopy

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped unitInterval

namespace Bost.Criterion.Universal

open KK Statement Analytic

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (p : X.Cycle Y.path) (d : X.Cycle Y) (t : I)
  (f : KasparovFiberEvaluation p.toKasparovCycle t d.toKasparovCycle)

local notation "M" => d.E.hilbert

set_option backward.isDefEq.respectTransparency false

def fiberPushT : p.E.hilbert.V →L[𝕜] (Y.alg.carrier →L[𝕜] d.E.hilbert.V) :=
  (M).right.flip.comp f.map

theorem fiberPushT_dense : Dense (Submodule.span 𝕜 (Set.range fun q : p.E.hilbert.V × Y.alg.carrier =>
    fiberPushT p d t f q.1 q.2) : Set (M).V) := by
  let U := Submodule.span 𝕜 (Set.range fun q : p.E.hilbert.V × Y.alg.carrier => fiberPushT p d t f q.1 q.2)
  have h (b : Y.alg.carrier) (x : (M).V) : (M).right b x∈U.topologicalClosure := by
    change (M).right b x ∈ (U.topologicalClosure : Set (M).V)
    rw [Submodule.topologicalClosure_coe]
    exact map_mem_closure (f := (M).right b) ((M).right b).continuous (f.dense x)
      (fun _ hz => by
        rcases hz with ⟨e,rfl⟩
        exact Submodule.subset_span ⟨(e,b),rfl⟩)
  intro x
  change x∈(U.topologicalClosure : Set (M).V)
  rw [Submodule.topologicalClosure_coe]
  refine closure_minimal (s:=Set.range fun b : Y.alg.carrier => (M).right b x)
    ?_ isClosed_closure ?_
  · rintro _ ⟨b,rfl⟩
    exact h b x
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b,hb⟩ := exists_right_near Y (M) x ε hε
    exact ⟨_,⟨b,rfl⟩,by rwa [dist_eq_norm]⟩

def fiberPushWitness : KasparovCycle.PushWitness p.toKasparovCycle (Y.ev t).toHom d.toKasparovCycle where
  T := fiberPushT p d t f
  inner e e' b b' := by
    change (M).inner ((M).right b (f.map e)) ((M).right b' (f.map e'))=_
    rw [(M).inner_right_left,(M).inner_right,f.inner]
    rfl
  right e b b' := (M).right_mul b b' (f.map e)
  dense := fiberPushT_dense p d t f
  rep a e b := by
    change d.representation a ((M).right b (f.map e))=(M).right b (f.map (p.representation a e))
    rw [(d.representation_star a).rightLinear,f.representation]
  grading e b := by
    change d.grading.val ((M).right b (f.map e))=(M).right b (f.map (p.grading.val e))
    rw [((M).isAdjoint_star d.grading).rightLinear,f.grading]
  act g e b := by
    change d.E.act g ((M).right b (f.map e))=(M).right (Y.alg.action g b) (f.map (p.E.act g e))
    rw [d.E.act_right,f.action]
  operator e b := by
    change d.operator.val ((M).right b (f.map e))=(M).right b (f.map (p.operator.val e))
    rw [((M).isAdjoint_star d.operator).rightLinear,f.operator]

end Bost.Criterion.Universal
