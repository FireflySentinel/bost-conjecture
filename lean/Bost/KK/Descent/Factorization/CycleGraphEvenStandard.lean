module

public import Bost.KK.Descent.Factorization.CycleGraphData

@[expose] public noncomputable section

open TopologicalSpace ContinuousLinearMap

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal KK.Group

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y)

local notation "M" => c.E.hilbert
abbrev evenExtraModule := (selfCycle (EquivHom.zero X Y)).E.hilbert
local notation "N" => evenExtraModule (X:=X) (Y:=Y)
local notation "D" => c.E.hilbert.adjointable
abbrev evenTargetAdjointable := (addEvenStandard c).E.hilbert.adjointable
local notation "D'" => evenTargetAdjointable c

set_option backward.isDefEq.respectTransparency false

local instance cycleEvenGraphCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleEvenGraphRealAlgebra : NormedAlgebra ℝ ↥D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleEvenGraphTargetRealAlgebra : NormedAlgebra ℝ ↥D' := NormedAlgebra.restrictScalars ℝ 𝕜 _

def zeroPairHom : D →⋆ₙₐ[𝕜] (↥D × ↥(N).adjointable) where
  toFun T := (T,0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (zero_add 0).symm
  map_smul' r _ := Prod.ext rfl (smul_zero r).symm
  map_mul' _ _ := Prod.ext rfl (zero_mul 0).symm
  map_star' _ := Prod.ext rfl (star_zero _).symm

def addEvenAmp : D →⋆ₙₐ[𝕜] D' :=
  (diagAdj (M) (N)).toNonUnitalStarAlgHom.comp (zeroPairHom c)

theorem addEvenAmp_compact (T : D) (hT : T.val ∈ (M).compactOperators) :
    (addEvenAmp c T).val ∈ (addEvenStandard c).E.hilbert.compactOperators :=
  diagOp_mem_compact (M) (N) hT ((N).compactOperators.zero_mem)

theorem addEvenAmp_equivariant (g : G) (T : D) :
    addEvenAmp c (translateAction c g T) = translateAction (addEvenStandard c) g (addEvenAmp c T) := by
  apply Subtype.ext
  change diagOp (M) (N) (c.E.translateMap g T.val) 0 =
    (sumEquivariant c.E (selfCycle (EquivHom.zero X Y)).E).translateMap g (diagOp (M) (N) T.val 0)
  rw [sumEquivariant_translateMap_diagOp,map_zero]

theorem addEvenAmp_rep (a : X.alg.carrier) : addEvenAmp c (repHom c a) = repHom (addEvenStandard c) a := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply SumSpace.ext
  · rfl
  · change (0 : Y.alg.carrier) = (0 : Y.alg.carrier) * (show Y.alg.carrier from x.2)
    rw [zero_mul]

theorem addEvenAmp_left (T : D) : addEvenAmp c (evenProjection c * T) = evenProjection (addEvenStandard c) * addEvenAmp c T := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply SumSpace.ext
  · rfl
  · change 0 = ((1/2 : ℝ):𝕜) • ((0 : Y.alg.carrier) + 0)
    simp

theorem addEvenAmp_right (T : D) : addEvenAmp c (T * evenProjection c) = addEvenAmp c T * evenProjection (addEvenStandard c) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply SumSpace.ext <;> rfl

theorem addEvenAmp_operator (T : D) : addEvenAmp c (T * c.operator) = addEvenAmp c T * (addEvenStandard c).operator := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply SumSpace.ext <;> rfl

def addEvenGraphData : CycleGraphMapData c (addEvenStandard c) (EquivHom.id X) where
  amp := addEvenAmp c
  compact := addEvenAmp_compact c
  equivariant := addEvenAmp_equivariant c
  rep := addEvenAmp_rep c
  left := addEvenAmp_left c
  right := addEvenAmp_right c
  operator := addEvenAmp_operator c

end Bost.KK.Factorization
