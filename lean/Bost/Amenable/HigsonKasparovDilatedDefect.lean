module

public import Bost.Amenable.HigsonKasparovDilatedBott

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Polynomial Bost.Analytic Bost.KK.Factorization
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

section Multiplier

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)
local notation "Φ" => dualDiracMorphism H unitTime

local instance factDilatedDefect1 : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) := ⟨hilbertAlgebra_isCStar⟩

local instance defectCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

def dilatedDefect (g : G) (s : Ici (1:ℝ)) : HilbertAlgebra H :=
  bottEquivarianceElement A g+
    (hilbertAlgebraAction A g (Φ (bottDilationDefect s))-Φ (bottDilationDefect s))

local notation "E" => Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A)

local instance defectPreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

omit [CompleteSpace H] in
theorem hilbertLeft_translate (g : G) (b : HilbertAlgebra H) :
    (E).translate g (hilbertLeft A hlinear hcocycle b) =
      hilbertLeft A hlinear hcocycle (hilbertAlgebraAction A g b) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  change hilbertAlgebraAction A g (b*hilbertAlgebraAction A g⁻¹ x) = hilbertAlgebraAction A g b*x
  rw [map_mul,← (hilbertAlgebraAction A).mul_apply,mul_inv_cancel,
    (hilbertAlgebraAction A).one_apply]

omit [CompleteSpace H] in
theorem dilatedBott_translate (g : G) (s : Ici (1:ℝ)) :
    (E).translate g (dilatedBott A hlinear hcocycle s)-dilatedBott A hlinear hcocycle s =
      hilbertLeft A hlinear hcocycle (dilatedDefect A g s) := by
  have h₁ : (E).translate g (globalBottAdjointable H)-globalBottAdjointable H =
      hilbertLeft A hlinear hcocycle (bottEquivarianceElement A g) :=
    Subtype.ext (globalBottAdjointable_equivariance A g)
  have h₂ : (E).translate g (dilatedBott A hlinear hcocycle s) =
      (E).translate g (globalBottAdjointable H)+
        hilbertLeft A hlinear hcocycle
          (hilbertAlgebraAction A g (dualDiracMorphism H unitTime (bottDilationDefect s))) := by
    rw [← hilbertLeft_translate]
    exact Subtype.ext (map_add ((E).translateMap g) _ _)
  rw [h₂,dilatedDefect,map_add,map_sub,← h₁,dilatedBott]
  abel

omit [CompleteSpace H] [SeparableSpace H] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem norm_dilatedDefect_le (g : G) (s : Ici (1:ℝ)) :
    ‖dilatedDefect A g s‖ ≤ 2*‖A.cocycle g‖/(s:ℝ) := by
  let P₀ := affineOriginStage H
  let P' := finiteAffineMove A g P₀
  let Q := bottMoveStage A g
  have hP : finiteAffineDim H P₀ = 0 := pointStage_dim 0
  have hP' : finiteAffineDim H P' = 0 := finiteAffineMove_pointStage_dim A g 0
  let k := bottDilationDefect s
  have hm : finiteAffineMoveAlgEquiv A g P₀ (bottFunction k) = bottFunction k :=
    finiteAffineMove_bottFunction_point A g 0 _
  have he : hilbertAlgebraAction A g (Φ k)-Φ k = hilbertStageInclude H Q
      (finiteAffineTransition (bottMoveStage_right A g) (bottFunction k)-
        finiteAffineTransition (bottMoveStage_left A g) (bottFunction k)) := by
    rw [dualDirac_unitTime_apply,hilbertAlgebraAction_stage,hm,
      ← hilbertStageInclude_map H P' Q (bottMoveStage_right A g),
      ← hilbertStageInclude_map H P₀ Q (bottMoveStage_left A g),← map_sub]
  have hd : dilatedDefect A g s = hilbertStageInclude H Q
      (bottShiftDifference (bottMoveOffset A g) (bottOriginOffset A g)+
        (finiteAffineTransition (bottMoveStage_right A g) (bottFunction k)-
          finiteAffineTransition (bottMoveStage_left A g) (bottFunction k))) := by
    rw [dilatedDefect,he,map_add]
    rfl
  rw [hd,norm_hilbertStageInclude]
  refine (norm_finiteAffineTransition_defect_le (bottMoveStage_left A g) (bottMoveStage_right A g)
    hP hP' s).trans_eq ?_
  exact congrArg (fun r : ℝ => 2*r/(s:ℝ)) (bottMoveOffset_diff_norm A g)

omit [CompleteSpace H] [SeparableSpace H] in
theorem continuous_dilatedDefect (hcocycle' : Continuous A.cocycle)
    (hlinear' : ∀ x, Continuous fun g => A.linear g x) (s : Ici (1:ℝ)) :
    Continuous fun g : G => dilatedDefect A g s := by
  let _ := hilbertAlgebraAction_stronglyContinuous A hlinear' hcocycle'
  exact (continuous_bottEquivarianceElement A hcocycle').add
    ((IsometricAction.StronglyContinuous.continuous_orbit (α:=hilbertAlgebraAction A) _).sub
      continuous_const)

end Multiplier

end Bost.Amenable.HigsonKasparov
