module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section

open scoped Matrix

namespace Bost.Lafforgue

structure SymGroup (ι : Type) [Fintype ι] [DecidableEq ι] where
  G : Subgroup (GL ι ℝ)
  isClosed_G : IsClosed (G : Set (GL ι ℝ))
  transpose_mem : ∀ g ∈ G, ∃ h ∈ G,
    (h : Matrix ι ι ℝ) = (g : Matrix ι ι ℝ)ᵀ
  exp_smul_mem : ∀ A : Matrix ι ι ℝ, Aᵀ = A →
    (∃ g ∈ G, (g : Matrix ι ι ℝ) = NormedSpace.exp A) →
    ∀ t : ℝ, ∃ g ∈ G, (g : Matrix ι ι ℝ) = NormedSpace.exp (t • A)

end Bost.Lafforgue
