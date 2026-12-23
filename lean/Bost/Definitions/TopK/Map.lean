module

public import Definitions.TopK.Limit
public import Definitions.TopK.MatrixMap

@[expose] public section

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

def onFamily {a : ℕ} (p : Family 𝕜 A j a) : Family 𝕜 D j a :=
  post (onProj f) (by exact (onProjMap (𝕜 := 𝕜) (ι := Width 𝕜 a) f).val.continuous)
    (by exact (onProjMap (𝕜 := 𝕜) (ι := Width 𝕜 a) f).property.1) p

def onStage (j : ℤ) (a : ℕ) : Stage 𝕜 A j a →+ Stage 𝕜 D j a :=
  AddMonoidHom.mk' (fun p => Additive.ofMul
    (onPi _ (onProj f) (by exact (onProjMap (𝕜 := 𝕜) (ι := Width 𝕜 a) f).val.continuous)
      (by exact (onProjMap (𝕜 := 𝕜) (ι := Width 𝕜 a) f).property.1) p.toMul))
    (fun p q => congrArg Additive.ofMul (by
      exact (Coeff.onPiHom (axis 𝕜 j (a+1)) (onProj f)
        (onProjMap (𝕜 := 𝕜) (ι := Width 𝕜 a) f).val.continuous
        (onProjMap (𝕜 := 𝕜) (ι := Width 𝕜 a) f).property.1).map_mul p.toMul q.toMul))

variable [NeZero (BottData.d 𝕜)]

def map (j : ℤ) : K 𝕜 A j →+ K 𝕜 D j :=
  AddCommGroup.DirectLimit.map (onStage f j)
    (fun a b h => AddMonoidHom.ext (by
      have onPad {ι : Type} [Fintype ι] [DecidableEq ι] (p : Proj A ι) : onProj f (pad p) = pad (onProj f p) := by
        apply Subtype.ext
        change (onMatrix f (fromBlocks p.val 0 0 (base ι A))).submatrix (interleave ι ι) (interleave ι ι) = _
        have hf : onMatrix f (fromBlocks p.val 0 0 (base ι A)) =
            fromBlocks (onMatrix f p.val) (onMatrix f 0) (onMatrix f 0) (onMatrix f (base ι A)) :=
          fromBlocks_map p.val 0 0 (base ι A) f
        have hb : onMatrix f (base ι A) = base ι D :=
          congrArg Subtype.val (onProjMap (ι := ι) f).property.1
        rw [hf, map_zero, hb]
        rfl

      have onStructure {ι : Type} [Fintype ι] [DecidableEq ι] (v : Euclid (B 𝕜)) (p : Proj A ι) :
          onProj f (structureMap v p) = structureMap v (onProj f p) := by
        change onProj f (pad (bott v p)) = pad (bott v (onProj f p))
        rw [onPad]
        exact congrArg pad ((onProjMap (ι := ι) f).property.2 v p)

      have onFamily_advance {a : ℕ} (p : Family 𝕜 A j a) :
          onFamily f (advance p) = advance (onFamily f p) :=
        GenLoop.ext _ _ fun x => onStructure (expand 1 (fun i => x (.inr i))) (p (fun i => x (.inl i)))

      have onStage_step {a : ℕ} (x : Stage 𝕜 A j a) :
          onStage f j (a+1) (step 𝕜 A j a x) = step 𝕜 D j a (onStage f j a x) := by
        obtain ⟨p, hp⟩ := Quotient.exists_rep x.toMul
        have hx : x = element p := congrArg Additive.ofMul hp.symm
        subst x
        change element (onFamily f (advance p)) = element (advance (onFamily f p))
        rw [onFamily_advance]

      intro x
      change onStage f j b (transition 𝕜 A j a b h x) = transition 𝕜 D j a b h (onStage f j a x)
      induction b,h using Nat.le_induction with
      | base => simp only [transition, Nat.leRec_self, AddMonoidHom.id_apply]
      | succ b h ih =>
        have hA : transition 𝕜 A j a (b+1) (Nat.le.step h) =
            (step 𝕜 A j b).comp (transition 𝕜 A j a b h) := Nat.leRec_succ _ _ h
        have hD : transition 𝕜 D j a (b+1) (Nat.le.step h) =
            (step 𝕜 D j b).comp (transition 𝕜 D j a b h) := Nat.leRec_succ _ _ h
        rw [hA, hD, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, onStage_step, ih]))

end Bost.TopK
