module

public import Definitions.TopK.Sized
public import Definitions.Analytic.RelativeK

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy
open Bost.TopK Bost.Spec

namespace Bost.Statement

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]

def idempotentProjection {n : ℕ} (p : Matrix (Fin n) (Fin n) R) (hp : p * p = p) :
    Proj R (Fin n) :=
  ⟨Matrix.fromBlocks 1 0 0 p, by simp [Matrix.fromBlocks_multiply, hp]⟩

def idempotentCube {n : ℕ} (p : Matrix (Fin n) (Fin n) R) (hp : p * p = p) :
    Cubes R (Fin n) (axis 𝕜 0 0) :=
  ⟨ContinuousMap.const _ (idempotentProjection p hp), fun _ ⟨i, _⟩ => Fin.elim0 i⟩

def idempotentClass {n : ℕ} (p : Matrix (Fin n) (Fin n) R) (hp : p * p = p) : K 𝕜 R 0 :=
  classAt (𝕜 := 𝕜) (j := 0) 0 (Cubes.susp (idempotentCube 𝕜 p hp))

end Bost.Statement
