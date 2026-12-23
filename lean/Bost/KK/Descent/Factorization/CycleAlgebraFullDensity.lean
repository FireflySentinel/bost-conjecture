module

public import Bost.KK.Descent.Factorization.CycleAlgebraGraphProduct

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c) (s : EvenStandard c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "A" => cycleAlgebra c hc
local notation "B" => compact (Matrix2.E X)
local notation "P" => evenProjection c
local notation "V" => CornerMultiplier.moduleSub (cycleCorner c hc)
local notation "C" => s.cornerData

set_option backward.isDefEq.respectTransparency false

local instance cycleDensityFactIsCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

include s in
set_option backward.isDefEq.respectTransparency true in
theorem graphLift_mem_fullSpan (T : B) : graphLift c hc T ∈ fullSpan c hc := by
  change (graphLiftCLM c hc) T ∈ fullSpan c hc
  refine map_matrixSum_mem (𝕜 := 𝕜) (U := ↥B) (W := ↥A) (graphLiftCLM c hc) (fullSpan c hc)
    (fun i j => matrixUnit i j (Matrix2.entry X T i j)) T (sum_matrixUnit T) ?_
  intro i j
  exact graphLift_unit_mem c hc s i j (Matrix2.entry X T i j)

include s in
theorem cycleCorner_full : Dense (Submodule.span 𝕜 (Set.range fun z : V × V => z.1.val*star z.2.val) : Set A) := by
  intro a
  change a ∈ fullSpan c hc
  let T := a.val.2-liftMatrix c a.val.1
  have hT : T.val ∈ (M).compactOperators := (cycleAlgebra_mem c hc a.val).mp a.property
  have e : a=graphLift c hc a.val.1+compactGraph c hc ⟨T,hT⟩ := by
    apply Subtype.ext; apply Prod.ext
    · exact (add_zero _).symm
    · change a.val.2=liftMatrix c a.val.1+(a.val.2-liftMatrix c a.val.1)
      abel
  rw [e]
  exact (fullSpan c hc).add_mem (graphLift_mem_fullSpan c hc s _) (compactGraph_mem_fullSpan c hc s _)

end Bost.KK.Factorization
