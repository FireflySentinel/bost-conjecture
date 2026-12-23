module

public import Bost.CoefficientAssembly.BottSystem
public import Bost.TopK.Map

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy
open Bost.Spec GenLoop

namespace Bost.CoefficientAssembly.BottSystem

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {D E : Type*} [NormedRing D] [NormedAlgebra 𝕜 D] [NormedRing E] [NormedAlgebra 𝕜 E]
    {S : BottSystem 𝕜 D} {T : BottSystem 𝕜 E}
    {f : D →A[𝕜] E} {g : E →A[𝕜] D}

structure CoeffMap (f : D →A[𝕜] E) (S : BottSystem 𝕜 D) (T : BottSystem 𝕜 E) where
  stage : ∀ a, S.Space a → T.Space a
  continuous_stage : ∀ a, Continuous (stage a)
  stage_base : ∀ a, stage a (S.base a) = T.base a
  stage_bott : ∀ a v p, stage (a+1) (S.bott a v p) = T.bott a v (stage a p)
  stage_forget : ∀ a p, T.forget a (stage a p) = TopK.onProj f (S.forget a p)

namespace CoeffMap

variable (w : CoeffMap f S T) {a : ℕ} {j : ℤ}

def onFamily (p : S.Family j a) : T.Family j a :=
  Spec.post (w.stage a) (w.continuous_stage a) (w.stage_base a) p

theorem onFamily_advance (p : S.Family j a) :
    w.onFamily (S.advance p) = T.advance (w.onFamily p) :=
  GenLoop.ext _ _ fun _ => w.stage_bott a _ _

variable [NeZero (BottData.d 𝕜)]

def onStage (j : ℤ) (a : ℕ) : S.Stage j a →+ T.Stage j a :=
  AddMonoidHom.mk' (fun p => Additive.ofMul
    (Spec.onPi _ (w.stage a) (w.continuous_stage a) (w.stage_base a) p.toMul))
    (fun p q => congrArg Additive.ofMul
      (Coeff.onPi_mul (w.stage a) (w.continuous_stage a) (w.stage_base a) p.toMul q.toMul))

theorem onStage_step (z : S.Stage j a) :
    w.onStage j (a+1) (S.step j a z) = T.step j a (w.onStage j a z) := by
  obtain ⟨p, rfl⟩ := S.represents z
  change T.element (w.onFamily (S.advance p)) = T.element (T.advance (w.onFamily p))
  rw [w.onFamily_advance]

theorem onStage_transition (a b : ℕ) (h : a ≤ b) (z : S.Stage j a) :
    w.onStage j b (S.transition j a b h z) = T.transition j a b h (w.onStage j a z) := by
  induction b, h using Nat.le_induction with
  | base => rw [S.transition_self, T.transition_self]; rfl
  | succ b h ih =>
    rw [S.transition_succ a b h, T.transition_succ a b h, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, w.onStage_step, ih]

def map (j : ℤ) : S.Limit j →+ T.Limit j :=
  AddCommGroup.DirectLimit.map (w.onStage j)
    (fun a b h => AddMonoidHom.ext (w.onStage_transition a b h))

theorem map_evaluate (j : ℤ) :
    (T.evaluate j).comp (w.map j) = (TopK.map f j).comp (S.evaluate j) := by
  apply AddMonoidHom.ext
  intro x
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih a z =>
    obtain ⟨p, rfl⟩ := S.represents z
    simp only [AddMonoidHom.comp_apply, map, evaluate, AddCommGroup.DirectLimit.map_apply_of]
    change TopK.classOf (T.image (w.onFamily p)) = TopK.map f j (TopK.classOf (S.image p))
    rw [TopK.map_classOf]
    exact congrArg TopK.classOf (GenLoop.ext _ _ fun _ => w.stage_forget a _)

theorem map_comp_eq_id (v : CoeffMap g T S) (h : ∀ a p, v.stage a (w.stage a p) = p) (j : ℤ) :
    (v.map j).comp (w.map j) = AddMonoidHom.id (S.Limit j) := by
  apply AddMonoidHom.ext
  intro x
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih a z =>
    obtain ⟨p, rfl⟩ := S.represents z
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, map,
      AddCommGroup.DirectLimit.map_apply_of]
    exact congrArg (AddCommGroup.DirectLimit.of _ (S.transition j) a ∘ S.element)
      (GenLoop.ext (v.onFamily (w.onFamily p)) p fun _ => h a _)

end CoeffMap
end Bost.CoefficientAssembly.BottSystem
