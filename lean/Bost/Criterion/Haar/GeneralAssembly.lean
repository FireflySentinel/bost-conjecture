module

public import Bost.Criterion.Haar.AssemblyDegrees
public import Bost.KTheory.Uncurrying

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open TopologicalSpace Topology Filter Set
open scoped ZeroAtInfty


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] {A : GAlgebra.{u} 𝕜 G}
  [A.action.StronglyContinuous] [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)]

namespace Stages


variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]


variable {V W : CocompactSubspace G S}


open KTheory TopK Spec

variable (j : ℤ)
local notation "m" => degreeDim 𝕜 j

attribute [local instance] strongSusp factSusp

local notation "IdA" => NonUnitalStarAlgHom.id 𝕜 A.carrier

theorem evaluation_factor_apply
    {P Q : Type*} [NonUnitalNormedRing P] [NormedSpace 𝕜 P] [IsScalarTower 𝕜 P P]
    [SMulCommClass 𝕜 P P] [NonUnitalNormedRing Q] [NormedSpace 𝕜 Q] [IsScalarTower 𝕜 Q Q]
    [SMulCommClass 𝕜 Q Q] {a r : ℕ}
    {f g : NonUnitalK 𝕜 (I := P) 0 →+ NonUnitalK 𝕜 (I := Q) j}
    (h : f = g)
    (p : Cubes (BanachUnitization 𝕜 P) (Fin r) (axis 𝕜 0 (a + 1)))
    (q : Cubes (BanachUnitization 𝕜 Q) (Fin r) (axis 𝕜 j (a + 1)))
    (he : RepresentsEvaluation (j := j) f p q) :
    ∀ x, classAt a p = x.val → (g x).val = classAt a q := by
  subst g
  exact he

theorem isAssembly (F : Descent.{u,v} 𝕜 μ) (hF : IsDescent μ F) :
    IsAssembly μ A j F (allDegrees (S := S) μ j) := by
  intro Y x
  refine ⟨representatives μ j F Y x, ?_⟩
  intro B hB ι hι he _ a r p q h
  obtain ⟨⟨z, y, e, he', ⟨w⟩, hy, hk⟩, hu⟩ := h
  have h₁ := allDegrees_push μ j F hF Y x B hB ι hι he z y w hy e he'
  let k := cutoffImage μ F Y (B.susp m) (Quotient.mk _ z) e he'
  have hf := uncurryingKMap_factor μ (A := A) (C := B) ι hι he (j := j)
  unfold EvaluationFactorEquation at hf
  have ha := uncurryingKMap_apply μ (A := A) (C := B) ι hι he (j := j) hu
  have h₄ := hk.symm
  rw [h₁]
  have heval := evaluation_factor_apply j (P := GAlgebra.Crossed μ (B.susp m))
    (Q := GAlgebra.Crossed μ A) hf p q
  exact heval ha k h₄

end Stages
end Bost.Criterion.Haar
