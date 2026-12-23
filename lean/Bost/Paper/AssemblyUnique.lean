module

public import Bost.Statement.AssemblyIso
public import Bost.Criterion.Haar.StageAddition

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Bost.Paper

open Statement Analytic Criterion.Haar.Stages

universe u v

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
  [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  {A : GAlgebra.{u} 𝕜 G} [A.action.StronglyContinuous] {j : ℤ}

omit [T2Space X] in
theorem assembly_unique (F : Descent.{u,v} 𝕜 μ)
    (m n : Ktop.{u,v,u} 𝕜 X A j → NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j)
    (hm : IsAssembly μ A j F m) (hn : IsAssembly μ A j F n) : m = n := by
  funext x
  refine Quot.inductionOn x ?_
  rintro ⟨Y, a⟩
  obtain ⟨c, rfl⟩ := Quotient.exists_rep a
  obtain ⟨B, hB, φ, hφ, he, hsc, r, l, p, q, h⟩ := (hm Y c).1
  let : (B.susp (degreeDim 𝕜 j)).action.StronglyContinuous := hsc
  apply Subtype.ext
  exact ((hm Y c).2 B hB φ hφ he r l p q h).trans
    ((hn Y c).2 B hB φ hφ he r l p q h).symm

end Bost.Paper
