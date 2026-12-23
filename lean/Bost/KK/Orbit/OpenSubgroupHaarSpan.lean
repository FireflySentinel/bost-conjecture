module

public import Bost.KK.Orbit.OpenSubgroupHaarIndicators

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty ENNReal symmDiff
open CategoryTheory MeasureTheory MeasureTheory.Measure Set Filter Topology

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] Obj.res Obj.pullback StarObj

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [SigmaFinite μ] [μ.InnerRegular]
  (U : OpenSubgroup G) (X : Obj.{u} 𝕜 U)

local notation "A" => X.alg.carrier
local notation "D" => C₀(Cosets U,A)
local notation "BA" => indAction U X
local notation "R" => HaarCrossedProduct BA μ
local notation "MF" => haarMatrixFamily μ U X

theorem haarMatrixFamily_spans : (MF).Spans := by
  let S : Submodule 𝕜 R := Submodule.span 𝕜 (MF).coordinates
  intro a
  change a ∈ S.topologicalClosure
  let Q : Set D := Set.range fun p : Cosets U × A => HilbertModule.singletonSection p.1 p.2
  have hQ : Dense (Submodule.span 𝕜 Q : Set D) := singleton_dense (𝕜 := 𝕜) (V := A) (I := Cosets U)
  let T : Lp D 1 μ →L[𝕜] R := ContinuousLinearMap.id 𝕜 (Lp D 1 μ)
  have hRank : ∀ (x : D), x ∈ Q → ∀ (E : Set G) (hE : MeasurableSet E) (hf : μ E ≠ ∞),
      T (indicatorConstLp 1 hE hf x) ∈ S.topologicalClosure := by
    rintro _ ⟨⟨i,b⟩,rfl⟩ E hE hf
    change (show R from indicatorConstLp 1 hE hf (HilbertModule.singletonSection i b)) ∈ S.topologicalClosure
    exact mem_closure_of_tendsto (cellIndicator_tendsto μ U X i b hE hf)
      (Eventually.of_forall (cellIndicator_mem_span μ U X i b hE hf))
  exact map_L1_denseSpan_mem (ν := μ) (V := D) (W := R) Q hQ S.topologicalClosure S.isClosed_topologicalClosure T hRank a

end Bost.KK.Orbit
