module

public import Bost.KK.Descent.Factorization.CycleAlgebraCornerCore
public import Bost.KK.Descent.Factorization.CycleAlgebraFullMaps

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

local instance cycleCompactDensityFactIsCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

def fullSpan : Submodule 𝕜 A :=
  (Submodule.span 𝕜 (Set.range fun z : V × V => z.1.val*star z.2.val)).topologicalClosure

theorem fullSpan_closed : IsClosed (fullSpan c hc : Set A) :=
  Submodule.isClosed_topologicalClosure _

theorem mul_star_mem_fullSpan (x y : V) : x.val*star y.val ∈ fullSpan c hc :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x,y),rfl⟩)

theorem compactGraph_mem_right (x : (M).V) (b : Y.alg.carrier) :
    compactGraph c hc ((C).compactRankOne x (s.create b)) ∈ V := by
  apply ((cycleCorner c hc).mem_moduleSub _).mpr
  apply Subtype.ext; apply Prod.ext
  · apply Subtype.ext
    change (0 : (Matrix2.E X).hilbert.adjointable)*Matrix2.projection X=0
    rw [zero_mul]
  · apply Subtype.ext
    change (M).rankOne x (s.create b)*(P).val=(M).rankOne x (s.create b)
    rw [(M).rankOne_mul_adjointable,evenProjection_star,s.projection_create]

theorem compactGraph_right_rankOne_mem (v w : (M).V) (b d : Y.alg.carrier) :
    compactGraph c hc ((C).compactRankOne ((M).right (star b*d) v) w) ∈ fullSpan c hc := by
  let x : V := ⟨compactGraph c hc ((C).compactRankOne v (s.create b)),compactGraph_mem_right c hc s v b⟩
  let y : V := ⟨compactGraph c hc ((C).compactRankOne w (s.create d)),compactGraph_mem_right c hc s w d⟩
  have h := mul_star_mem_fullSpan c hc x y
  convert h using 1
  apply Subtype.ext
  apply Prod.ext
  · change 0=0*star 0; rw [zero_mul]
  · exact congrArg Subtype.val (rankOne_product c s v w b d).symm

theorem compactGraph_right_mem (v w : (M).V) (b : Y.alg.carrier) :
    compactGraph c hc ((C).compactRankOne ((M).right b v) w) ∈ fullSpan c hc := by
  let L : Y.alg.carrier →L[𝕜] A :=
    (compactGraphCLM c hc).comp (((C).compactRankOneCLM w).comp ((M).right.flip v))
  change L b ∈ fullSpan c hc
  refine closedSpan_map (𝕜 := 𝕜) (U := Y.alg.carrier) (W := ↥A) L (fullSpan c hc)
    (fullSpan_closed c hc) (S := Set.range fun p : Y.alg.carrier × Y.alg.carrier => p.1 * star p.2)
    b (RealCStar.mem_closure_span_mul_star_rclike Y.admissible.2.1 b) ?_
  rintro _ ⟨⟨a,d⟩,rfl⟩
  change compactGraph c hc ((C).compactRankOne ((M).right (a*star d) v) w) ∈ fullSpan c hc
  simpa only [star_star] using compactGraph_right_rankOne_mem c hc s v w (star a) (star d)

theorem compactGraph_rankOne_mem (v w : (M).V) :
    compactGraph c hc ((C).compactRankOne v w) ∈ fullSpan c hc := by
  have hgen : ∃ x : ℕ → (M).V, Dense
      (Submodule.span 𝕜 {z : (M).V | ∃ n b, (M).right b (x n) = z} : Set (M).V) := c.countablyGenerated
  obtain ⟨x,hx⟩ := hgen
  let L : (M).V →L[𝕜] A := (compactGraphCLM c hc).comp ((C).compactRankOneCLM w)
  change L v ∈ fullSpan c hc
  refine closedSpan_map (𝕜 := 𝕜) (U := (M).V) (W := ↥A) L (fullSpan c hc)
    (fullSpan_closed c hc) (S := {z : (M).V | ∃ n b, (M).right b (x n) = z}) v (hx v) ?_
  rintro _ ⟨n,b,rfl⟩
  exact compactGraph_right_mem c hc s (x n) w b

include s in
theorem compactGraph_mem_fullSpan (T : compact c.E) :
    compactGraph c hc T ∈ fullSpan c hc := by
  change (compactGraphCLM c hc) T ∈ fullSpan c hc
  refine closedSpan_map (𝕜 := 𝕜) (U := ↥(compact c.E)) (W := ↥A) (compactGraphCLM c hc)
    (fullSpan c hc) (fullSpan_closed c hc) (S := Set.range fun p : (M).V × (M).V => (C).compactRankOne p.1 p.2)
    T ((C).compactRankOne_dense T) ?_
  rintro _ ⟨⟨v,w⟩,rfl⟩
  exact compactGraph_rankOne_mem c hc s v w

end Bost.KK.Factorization
