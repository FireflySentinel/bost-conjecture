module

public import Bost.Criterion.Haar.Objects
public import Bost.Criterion.Haar.Functor
public import Bost.TopSide.Statement

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open TopSide
open scoped ZeroAtInfty


variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ]
  [LocallyCompactSpace G] [T2Space G]


variable [NeZero (BottData.c 𝕜)]

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X]
  {Y W : CocompactSubspace G X}
variable [ProperSMul G X]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] in
theorem projection_exists (e : GAlgebra.Crossed μ (functionAlgebra 𝕜 Y))
    (he : IsCutoffProjection μ Y e) : ∃ c : Cutoff μ Y, e = c.projection 𝕜 (-1/2) := by
  obtain ⟨_,f,hf,hn,hi,ha⟩ := he
  let c : Cutoff μ Y := ⟨f,hf,hn,hi⟩
  refine ⟨c, HaarCrossedProduct.ext ?_⟩
  filter_upwards [ha, HaarCrossedProduct.coe_ofIntegrable
    (α := zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y) (A := 𝕜))
    (c.coefficient 𝕜 (-1/2)) (c.integrable_coefficient 𝕜 _)] with g hg hg'
  have h : c.projection 𝕜 (-1/2) g = c.coefficient 𝕜 (-1/2) g := hg'
  refine Eq.trans ?_ h.symm
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  rw [Cutoff.coefficient_apply, RCLike.algebraMap_eq_ofReal, modularPower, modularFunction,
    show (-1/2 : ℝ) = -(1/2) by ring]
  exact hg y

def cutoff (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NeZero (BottData.c 𝕜)] (Y : CocompactSubspace G X) :
    NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ (functionAlgebra 𝕜 Y)) 0 := by
  have h := Y.cutoffClass μ 𝕜
  exact h

theorem cutoff_eq (e : GAlgebra.Crossed μ (functionAlgebra 𝕜 Y))
    (he : IsCutoffProjection μ Y e) :
    cutoff μ 𝕜 Y = idealIdempotentKZero (𝕜 := 𝕜) e he.1 := by
  obtain ⟨c,rfl⟩ := projection_exists μ e he
  have h := Y.cutoffClass_eq 𝕜 c (-1/2)
  exact h

def evalK {A B : GAlgebra.{u} 𝕜 G} [A.action.StronglyContinuous] [B.action.StronglyContinuous]
    (f : NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) 0 →+
      NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ B) 0)
    (x : NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) 0) :
    NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ B) 0 :=
  f x

theorem cutoff_restrict (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NeZero (BottData.c 𝕜)] (h : Y ≤ W) :
    evalK μ (A := functionAlgebra 𝕜 W) (B := functionAlgebra 𝕜 Y)
      (crossedComparison μ (functionAlgebra 𝕜 W) (functionAlgebra 𝕜 Y) (restrictHom h)
      (continuous (restrict h)) (restrictHom_equivariant h) (continuous_crossed μ (restrict h)))
        (cutoff μ 𝕜 W) = cutoff μ 𝕜 Y := by
  have k := CocompactSubspace.restrictHom_cutoffClass (μ := μ) 𝕜 h
  unfold Cutoff.restrictHom instNonUnitalNormedRingCutoffAlgebra instNormedSpaceCutoffAlgebra
    CutoffAlgebra at k
  unfold evalK crossedComparison cutoff
  dsimp only [GAlgebra.Crossed, functionAlgebra, restrictHom]
  exact k

end Bost.Criterion.Haar
