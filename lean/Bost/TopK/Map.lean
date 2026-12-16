import Bost.TopK.MatrixMap
import Bost.TopK.Limit

/-! # Functoriality of periodic topological K-theory -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}

variable {A D : Type*} [NormedRing A] [NormedRing D] [NormedAlgebra 𝕜 A] [NormedAlgebra 𝕜 D]
    (f : A →A[𝕜] D)
open Telescope

omit [BottData 𝕜] in
theorem onPad (p : Proj A ι) : onProj f (pad p) = pad (onProj f p) := by
  apply Subtype.ext
  change (onMatrix f (fromBlocks p.val 0 0 (base ι A))).submatrix (interleave ι ι) (interleave ι ι) = _
  rw [onBlocks,map_zero,onBase]
  rfl

theorem onStructure (v : Euclid (B 𝕜)) (p : Proj A ι) :
    onProj f (structureMap v p) = structureMap v (onProj f p) := by
  rw [structureMap,onPad,onBott]
  rfl

def onFamily {a : ℕ} (p : Family 𝕜 A j a) : Family 𝕜 D j a :=
  post (onProj f) (onProj_continuous f) (onProj_ref f) p

theorem onFamily_val {a : ℕ} (p : Family 𝕜 A j a) (x : axis 𝕜 j (a+1) → I) :
    (onFamily f p x).val = f.toAlgHom.toRingHom.mapMatrix (p x).val := rfl

theorem onFamily_advance {a : ℕ} (p : Family 𝕜 A j a) :
    onFamily f (advance p) = advance (onFamily f p) :=
  GenLoop.ext _ _ fun x => onStructure f (expand 1 (fun i => x (.inr i))) (p (fun i => x (.inl i)))

def onStage (j : ℤ) (a : ℕ) : Stage 𝕜 A j a →+ Stage 𝕜 D j a :=
  AddMonoidHom.mk' (fun p => Additive.ofMul
    (onPi _ (onProj f) (onProj_continuous f) (onProj_ref f) p.toMul))
    (fun p q => congrArg Additive.ofMul (Coeff.onPi_mul _ _ _ p.toMul q.toMul))

theorem onStage_element {a : ℕ} (p : Family 𝕜 A j a) :
    onStage f j a (element p) = element (onFamily f p) := rfl

variable [NeZero (BottData.d 𝕜)]

theorem onStage_step {a : ℕ} (x : Stage 𝕜 A j a) :
    onStage f j (a+1) (step 𝕜 A j a x) = step 𝕜 D j a (onStage f j a x) := by
  obtain ⟨p,rfl⟩ := represents x
  rw [step_element,onStage_element,onStage_element,step_element,onFamily_advance]

theorem onStage_transition (a b : ℕ) (h : a ≤ b) (x : Stage 𝕜 A j a) :
    onStage f j b (transition 𝕜 A j a b h x) =
      transition 𝕜 D j a b h (onStage f j a x) := by
  induction b,h using Nat.le_induction with
  | base => rw [identity,identity]; rfl
  | succ b h ih =>
    rw [successor _ _ _ a b h,successor _ _ _ a b h,AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply,onStage_step,ih]

/-- The homomorphism of K-groups induced by a continuous algebra homomorphism. -/
def map (j : ℤ) : K 𝕜 A j →+ K 𝕜 D j :=
  AddCommGroup.DirectLimit.map (onStage f j)
    (fun a b h => AddMonoidHom.ext (onStage_transition f a b h))

theorem map_classOf {a : ℕ} (p : Family 𝕜 A j a) :
    map f j (classOf p) = classOf (onFamily f p) := by
  unfold map classOf
  rw [AddCommGroup.DirectLimit.map_apply_of,onStage_element]

theorem map_id :
    map (ContinuousAlgHom.id 𝕜 A) j = AddMonoidHom.id (K 𝕜 A j) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,p,rfl⟩ := exists_family x
  rw [map_classOf,AddMonoidHom.id_apply]
  exact congrArg classOf (GenLoop.ext _ _ fun x => Subtype.ext (Matrix.ext fun _ _ => rfl))

theorem map_comp {E : Type*} [NormedRing E] [NormedAlgebra 𝕜 E] (g : D →A[𝕜] E) :
    map (g.comp f) j = (map g j).comp (map f j) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,p,rfl⟩ := exists_family x
  rw [map_classOf,AddMonoidHom.comp_apply,map_classOf,map_classOf]
  rfl

end Bost.TopK
