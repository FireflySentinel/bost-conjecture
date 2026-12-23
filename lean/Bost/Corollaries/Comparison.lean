module

public import Bost.Statement.Comparison
public import Bost.Corollaries.Factor

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open MeasureTheory MeasureTheory.Measure Bost.TopK Bost.Spec

namespace Bost.Corollaries

open Statement Analytic

universe u v w z

section Assembly

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  [NeZero (BottData.c 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
  {A : GAlgebra.{u} 𝕜 G} [A.action.StronglyContinuous] {j : ℤ}
  {D : Type z} [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
  [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]
  (i : GAlgebra.Crossed μ A →ₙₐ[𝕜] D) (hi : Continuous i)
  {F : Descent.{u,v} 𝕜 μ}
  {m : Ktop.{u,v,u} 𝕜 X A j → NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j}

theorem isComparisonAssembly_comp (hm : IsAssembly.{u,v} (X := X) μ A j F m) :
    IsComparisonAssembly.{u, v, z} (X := X) (D := D) μ A j i hi F
      ((nonUnitalKComparisonMap.{max u v, z} (E := GAlgebra.Crossed μ A) (R := D) i hi j :
      NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j →+ NonUnitalK.{z} 𝕜 (I := D) j) ∘ m) := by
  intro Y x B hB ι hι he _ a r p q h
  change TopK.map (unitizedComparisonContinuous.{max u v, z} i hi) j (m (Ktop.mk.{u,v,u} 𝕜 X A j Y x)).val = _
  rw [(hm Y x).2 B hB ι hι he a r p q h]
  exact map_classAt (unitizedComparisonContinuous.{max u v, z} i hi) a q

theorem comparisonAssembly_factor (hm : IsAssembly.{u,v} (X := X) μ A j F m)
    {n : Ktop.{u,v,u} 𝕜 X A j → NonUnitalK.{z} 𝕜 (I := D) j}
    (hn : IsComparisonAssembly.{u, v, z} (X := X) (D := D) μ A j i hi F n) :
    (nonUnitalKComparisonMap.{max u v, z} (E := GAlgebra.Crossed μ A) (R := D) i hi j :
      NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j →+ NonUnitalK.{z} 𝕜 (I := D) j) ∘ m = n := by
  funext x
  refine Quot.inductionOn x ?_
  intro p
  obtain ⟨Y, c⟩ := p
  refine Quotient.inductionOn c ?_
  intro c
  change ((nonUnitalKComparisonMap.{max u v, z} (E := GAlgebra.Crossed μ A) (R := D) i hi j :
      NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j →+ NonUnitalK.{z} 𝕜 (I := D) j) ∘ m)
      (Ktop.mk.{u,v,u} 𝕜 X A j Y c) =
    n (Ktop.mk.{u,v,u} 𝕜 X A j Y c)
  obtain ⟨B, hB, ι, hι, he, hsc, a, r, p, q, h⟩ := (hm Y c).1
  let := hsc
  apply Subtype.ext
  exact ((isComparisonAssembly_comp.{u, v, z} i hi hm) Y c B hB ι hι he a r p q h).trans
    (hn Y c B hB ι hι he a r p q h).symm

theorem assemblyComparisonResult_of_bost
    (h : (∃ F : Descent.{u,v} 𝕜 μ, IsDescent.{u,v} μ F) ∧
      ∀ F : Descent.{u,v} 𝕜 μ, IsDescent.{u,v} μ F →
        ∃ m : Ktop.{u,v,u} 𝕜 X A j → NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j,
          IsAssembly.{u,v} (X := X) μ A j F m ∧ Function.Bijective m) :
    AssemblyComparisonResult.{u, v, z} (X := X) μ A j i hi := by
  refine ⟨h.1, fun F hF => ?_⟩
  obtain ⟨m, hm, hb⟩ := h.2 F hF
  refine ⟨⟨_, isComparisonAssembly_comp.{u, v, z} i hi hm⟩, fun n hn => ?_⟩
  have hf := comparisonAssembly_factor.{u, v, z} i hi hm hn
  exact ⟨injective_iff_of_comp hb hf, surjective_iff_of_comp hb hf⟩

end Assembly

end Bost.Corollaries
