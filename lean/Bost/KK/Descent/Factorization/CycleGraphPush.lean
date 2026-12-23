module

public import Bost.KK.Descent.Factorization.CycleGraphData
public import Bost.KK.Associativity.AmplificationContinuity
public import Bost.KK.Descent.Push

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal Associativity

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Y' : Obj.{u} 𝕜 G} (c : X.Cycle Y) (d : X.Cycle Y') (g : EquivHom Y Y')
  (w : KasparovCycle.PushWitness c.toKasparovCycle g.toHom d.toKasparovCycle)

local notation "D" => c.E.hilbert.adjointable
local notation "D'" => d.E.hilbert.adjointable

set_option backward.isDefEq.respectTransparency false

local instance cyclePushSourceCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cyclePushTargetCStar : Fact (IsCStar 𝕜 Y'.alg.carrier) := ⟨Y'.admissible.2.1⟩
local instance cyclePushSourceRealAlgebra : NormedAlgebra ℝ ↥D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cyclePushTargetRealAlgebra : NormedAlgebra ℝ ↥D' := NormedAlgebra.restrictScalars ℝ 𝕜 _

def pushAmp : D →⋆ₐ[𝕜] D' :=
  ampHom (x := c.toKasparovCycle) (y := (selfHomCycle g).toKasparovCycle) (z := d.toKasparovCycle)
    (T := w.T) w.inner w.dense

theorem pushAmp_apply (T : D) (e : c.E.hilbert.V) (b : Y'.alg.carrier) :
    (pushAmp c d g w T).val (w.T e b) = w.T (T.val e) b :=
  ampHom_apply (x := c.toKasparovCycle) (y := (selfHomCycle g).toKasparovCycle) (z := d.toKasparovCycle)
    (T := w.T) w.inner w.dense T e b

theorem pushAmp_rep (a : X.alg.carrier) : pushAmp c d g w (repHom c a) = repHom d a := by
  apply Subtype.ext
  apply Amplify.ext_of_T w.dense
  intro e b
  rw [pushAmp_apply]
  exact (w.rep a e b).symm

theorem pushAmp_grading : pushAmp c d g w c.grading = d.grading := by
  apply Subtype.ext
  apply Amplify.ext_of_T w.dense
  intro e b
  rw [pushAmp_apply]
  exact (w.grading e b).symm

theorem pushAmp_operator : pushAmp c d g w c.operator = d.operator := by
  apply Subtype.ext
  apply Amplify.ext_of_T w.dense
  intro e b
  rw [pushAmp_apply]
  exact (w.operator e b).symm

theorem pushAmp_projection : pushAmp c d g w (evenProjection c) = evenProjection d := by
  change pushAmp c d g w (((1/2 : ℝ):𝕜) • (1+c.grading)) = ((1/2 : ℝ):𝕜) • (1+d.grading)
  rw [map_smul,map_add,map_one,pushAmp_grading]

theorem pushAmp_translate (k : G) (T : D) :
    pushAmp c d g w (translateAction c k T) = translateAction d k (pushAmp c d g w T) := by
  exact (ampHom_translate (x := c.toKasparovCycle) (y := (selfHomCycle g).toKasparovCycle)
    (z := d.toKasparovCycle) (T := w.T) w.inner w.dense w.act k T).symm

theorem pushAmp_compact (T : D) (hT : T.val ∈ c.E.hilbert.compactOperators) :
    (pushAmp c d g w T).val ∈ d.E.hilbert.compactOperators :=
  Amplify.mem_compact_of_intertwine (M := c.E.hilbert) (N := d.E.hilbert) (η := g.toHom) (T := w.T)
    w.inner w.dense g.norm_le (exists_right_near Y c.E.hilbert) (pushAmp c d g w T).property hT
    (pushAmp_apply c d g w T)

def pushGraphData : CycleGraphMapData c d (EquivHom.id X) where
  amp := (pushAmp c d g w).toNonUnitalStarAlgHom
  compact := pushAmp_compact c d g w
  equivariant := pushAmp_translate c d g w
  rep := pushAmp_rep c d g w
  left T := (map_mul (pushAmp c d g w) (evenProjection c) T).trans
    (congrArg (fun z : D' => z * pushAmp c d g w T) (pushAmp_projection c d g w))
  right T := (map_mul (pushAmp c d g w) T (evenProjection c)).trans
    (congrArg (fun z : D' => pushAmp c d g w T * z) (pushAmp_projection c d g w))
  operator T := (map_mul (pushAmp c d g w) T c.operator).trans
    (congrArg (fun z : D' => pushAmp c d g w T * z) (pushAmp_operator c d g w))

end Bost.KK.Factorization
