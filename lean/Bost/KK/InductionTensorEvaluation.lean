module

public import Bost.KK.External.TensorAlgebraCore
public import Bost.Lafforgue.Dirac.Induced

@[expose] public noncomputable section

open Bost.Analytic Bost.Lafforgue.Dirac
open OAI.WeakPureInfiniteness Set Topology
open scoped BoundedContinuousFunction

namespace Bost.KK.External

set_option Elab.async false

attribute [local irreducible] spatialAmbientCStar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G)
  {P Q : Type (max u v)} [NonUnitalCStarAlgebra P] [NonUnitalCStarAlgebra Q]
  (α : IsometricAction ℂ G P) (β : IsometricAction ℂ K Q)
  [α.PreservesStar] [β.PreservesStar]

local notation "D" => Induced (C := Q) K β
local instance inducedTensorEvaluationCStar : NonUnitalCStarAlgebra D :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (inducedSubalgebra K β)

local notation "S" => MinimalTensor P D
local notation "M" => MinimalTensor P Q

section Evaluation

variable {C : Type*} [NonUnitalCStarAlgebra C] (δ : IsometricAction ℂ K C) [δ.PreservesStar]

def inducedEvaluation (g : G) : Induced K δ →⋆ₙₐ[ℂ] C where
  toFun f := f.val g
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

omit [IsTopologicalGroup G] in
@[simp] theorem inducedEvaluation_apply (g : G) (f : Induced K δ) :
    inducedEvaluation K δ g f = f.val g := rfl

end Evaluation

abbrev inducedTensorFiber (g : G) : S →⋆ₙₐ[ℂ] M :=
  minimalMapBoth (A := P) («D» := D) (A' := P) (D' := Q)
    (actionHom α g⁻¹) (inducedEvaluation K β g)

omit [IsTopologicalGroup G] in
@[simp] theorem inducedTensorFiber_elementary (g : G) (a : P) (f : D) :
    inducedTensorFiber (P := P) (Q := Q) K α β g (minimalElementary (A := P) (C := D) a f) =
      minimalElementary (A := P) (C := Q) (α g⁻¹ a) (f.val g) :=
  minimalMapBoth_elementary (A := P) («D» := D) (A' := P) (D' := Q)
    (actionHom α g⁻¹) (inducedEvaluation K β g) a f

variable {R : Type w} [NonUnitalCStarAlgebra R] (j : MinimalTensor P Q →⋆ₙₐ[ℂ] R)

include α j in
def inducedTensorEval (g : G) (z : S) : R :=
  j (inducedTensorFiber (P := P) (Q := Q) K α β g z)

omit [IsTopologicalGroup G] in
@[simp] theorem inducedTensorEval_elementary (g : G) (a : P) (f : D) :
    inducedTensorEval (P := P) (Q := Q) K α β j g (minimalElementary (A := P) (C := D) a f) =
      j (minimalElementary (A := P) (C := Q) (α g⁻¹ a) (f.val g)) :=
  congrArg j (inducedTensorFiber_elementary K α β g a f)

omit [IsTopologicalGroup G] in
theorem norm_inducedTensorEval_le (g : G) (z : S) :
    ‖(inducedTensorEval (P := P) (Q := Q) K α β j g z : R)‖ ≤ ‖z‖ :=
  (NonUnitalStarAlgHom.norm_apply_le j _).trans
    (NonUnitalStarAlgHom.norm_apply_le (inducedTensorFiber K α β g) z)

end Bost.KK.External
