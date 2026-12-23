module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public section

noncomputable section

namespace Bost.Analytic

variable {X N B : Type*} [TopologicalSpace X] [Fintype N] [DecidableEq N]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [CompactSpace X]

def continuousCStarMatrix : CStarMatrix N N C(X, B) →⋆ₙₐ[ℂ] C(X, CStarMatrix N N B) where
  toFun M := ⟨fun t => CStarMatrix.ofMatrix fun i j => M i j t,
    CStarMatrix.ofMatrixL.continuous.comp (continuous_pi fun i => continuous_pi fun j => (M i j).continuous)⟩
  map_zero' := ContinuousMap.ext fun _ => CStarMatrix.ext fun _ _ => rfl
  map_add' _ _ := ContinuousMap.ext fun _ => CStarMatrix.ext fun _ _ => rfl
  map_smul' _ _ := ContinuousMap.ext fun _ => CStarMatrix.ext fun _ _ => rfl
  map_star' _ := ContinuousMap.ext fun _ => CStarMatrix.ext fun _ _ => rfl
  map_mul' M N := by
    apply ContinuousMap.ext
    intro t
    apply CStarMatrix.ext
    intro i j
    change (M * N) i j t =
      (CStarMatrix.ofMatrix (fun i j => M i j t) * CStarMatrix.ofMatrix (fun i j => N i j t)) i j
    simp only [CStarMatrix.mul_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply]
    rfl

omit [DecidableEq N] [CompactSpace X] in
theorem continuousCStarMatrix_apply (M : CStarMatrix N N C(X, B)) (t : X) (i j : N) :
    continuousCStarMatrix M t i j = M i j t := rfl

omit [DecidableEq N] [CompactSpace X] in
theorem continuousCStarMatrix_injective :
    Function.Injective (continuousCStarMatrix (X := X) (N := N) (B := B)) := by
  intro M N h
  apply CStarMatrix.ext
  intro i j
  apply ContinuousMap.ext
  intro t
  exact congrArg (fun f : C(X, CStarMatrix _ _ B) => f t i j) h

local instance : PartialOrder C(X, B) := CStarAlgebra.spectralOrder C(X, B)
local instance : StarOrderedRing C(X, B) := CStarAlgebra.spectralOrderedRing C(X, B)
local instance : PartialOrder C(X, CStarMatrix N N B) := CStarAlgebra.spectralOrder C(X, CStarMatrix N N B)
local instance : StarOrderedRing C(X, CStarMatrix N N B) := CStarAlgebra.spectralOrderedRing C(X, CStarMatrix N N B)

omit [DecidableEq N] in
theorem norm_continuousCStarMatrix (M : CStarMatrix N N C(X, B)) :
    ‖continuousCStarMatrix M‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map continuousCStarMatrix continuousCStarMatrix_injective M

end Bost.Analytic
