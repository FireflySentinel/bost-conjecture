module

public import Bost.KK.Descent.Factorization.CycleAlgebraCompactDensity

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

local instance cycleGraphProductFactIsCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

include s in
theorem graphLift_of_element_mem (z : A) (hz : z ∈ fullSpan c hc) :
    graphLift c hc z.val.1 ∈ fullSpan c hc := by
  let T := liftMatrix c z.val.1 - z.val.2
  have hT : T.val ∈ (M).compactOperators := by
    have h := (cycleAlgebra_mem c hc z.val).mp z.property
    have hn := (M).compactOperators.neg_mem h
    change -(z.val.2.val - (liftMatrix c z.val.1).val) ∈ (M).compactOperators at hn
    rw [neg_sub] at hn
    change (liftMatrix c z.val.1).val - z.val.2.val ∈ (M).compactOperators
    exact hn
  have h := compactGraph_mem_fullSpan c hc s ⟨T,hT⟩
  have he : graphLift c hc z.val.1 = z + compactGraph c hc ⟨T,hT⟩ := by
    apply Subtype.ext; apply Prod.ext
    · change z.val.1 = z.val.1 + 0
      exact (add_zero _).symm
    · change liftMatrix c z.val.1 = z.val.2 + (liftMatrix c z.val.1-z.val.2)
      abel
  exact he.symm ▸ (fullSpan c hc).add_mem hz h

include s in
theorem graphLift_mul_star_mem (x y : V) (T : B) (hT : (x.val*star y.val).val.1 = T) :
    graphLift c hc T ∈ fullSpan c hc := by
  subst T
  exact graphLift_of_element_mem c hc s (x.val*star y.val) (mul_star_mem_fullSpan c hc x y)

include s in
set_option backward.isDefEq.respectTransparency true in
theorem graphLift_unit_product_mem (i j : Fin 2) (a b : X.alg.carrier) :
    graphLift c hc (matrixUnit i j (a*star b)) ∈ fullSpan c hc := by
  refine graphLift_mul_star_mem c hc s
    (⟨graphLift c hc (matrixUnit i 0 a),graphMatrixUnit_mem_right c hc i a⟩ : V)
    (⟨graphLift c hc (matrixUnit j 0 b),graphMatrixUnit_mem_right c hc j b⟩ : V)
    (matrixUnit i j (a*star b)) ?_
  change matrixUnit i 0 a * star (matrixUnit j 0 b) = matrixUnit i j (a*star b)
  exact graphUnit_product i j a b

include s in
theorem graphLift_unit_mem (i j : Fin 2) (a : X.alg.carrier) :
    graphLift c hc (matrixUnit i j a) ∈ fullSpan c hc := by
  let L : X.alg.carrier →L[𝕜] A := (graphLiftCLM c hc).comp (matrixUnitCLM i j)
  change L a ∈ fullSpan c hc
  refine closedSpan_map (𝕜 := 𝕜) (U := X.alg.carrier) (W := ↥A) L (fullSpan c hc)
    (fullSpan_closed c hc) (S := Set.range fun p : X.alg.carrier × X.alg.carrier => p.1 * star p.2)
    a (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 a) ?_
  rintro _ ⟨⟨a,b⟩,rfl⟩
  exact graphLift_unit_product_mem c hc s i j a b

theorem map_matrixSum_mem {U W : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (L : U →L[𝕜] W) (S : Submodule 𝕜 W)
    (m : Fin 2 → Fin 2 → U) (T : U) (he : (∑ i, ∑ j, m i j) = T)
    (hm : ∀ i j, L (m i j) ∈ S) : L T ∈ S := by
  rw [← he]
  simp only [map_sum]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => hm i j

end Bost.KK.Factorization
