module

public import Bost.Amenable.HigsonKasparovBottShiftLimit
public import Bost.Amenable.HigsonKasparovBottDefect

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Group G] (A : AffineData H G)

def bottMoveStage (g : G) : FiniteAffineStage H :=
  finiteAffineJoin (affineOriginStage H) (finiteAffineMove A g (affineOriginStage H))

theorem bottMoveStage_left (g : G) : affineOriginStage H ≤ bottMoveStage A g :=
  finiteAffineJoin_left _ _

theorem bottMoveStage_right (g : G) : finiteAffineMove A g (affineOriginStage H) ≤ bottMoveStage A g :=
  finiteAffineJoin_right _ _

def bottMoveOffset (g : G) : RealVec (finiteAffineDim H (bottMoveStage A g)) :=
  finiteStageOffset (bottMoveStage_right A g)

def bottOriginOffset (g : G) : RealVec (finiteAffineDim H (bottMoveStage A g)) :=
  finiteStageOffset (bottMoveStage_left A g)

theorem bottMoveOffset_diff_norm (g : G) :
    ‖bottOriginOffset A g-bottMoveOffset A g‖ = ‖A.cocycle g‖ := by
  let Q := bottMoveStage A g
  have h₁ := finiteStageOffset_intrinsic (bottMoveStage_left A g)
  have h₂ := finiteStageOffset_intrinsic (bottMoveStage_right A g)
  change finiteAffineIncl H Q (bottOriginOffset A g)+(finiteAffineOrigin H Q:H) = _ at h₁
  change finiteAffineIncl H Q (bottMoveOffset A g)+(finiteAffineOrigin H Q:H) = _ at h₂
  have h₀ : (finiteAffineOrigin H (finiteAffineMove A g (affineOriginStage H)):H) = A.cocycle g := by
    rw [← pointStage_origin_eq,finiteAffineMove_pointStage,pointStage_origin,affineIsometry_apply,map_zero,zero_add]
  rw [affineOriginStage_origin] at h₁
  rw [h₀] at h₂
  have he : finiteAffineIncl H Q (bottOriginOffset A g-bottMoveOffset A g) = -A.cocycle g := by
    rw [map_sub]
    calc
      _ = (finiteAffineIncl H Q (bottOriginOffset A g)+(finiteAffineOrigin H Q:H))-
        (finiteAffineIncl H Q (bottMoveOffset A g)+(finiteAffineOrigin H Q:H)) := by abel
      _ = _ := by rw [h₁,h₂,zero_sub]
  rw [← (finiteAffineIncl H Q).norm_map,he,norm_neg]

def bottEquivarianceElement (g : G) : HilbertAlgebra H :=
  hilbertStageInclude H (bottMoveStage A g) (bottShiftDifference (bottMoveOffset A g) (bottOriginOffset A g))

theorem norm_bottEquivarianceElement (g : G) :
    ‖bottEquivarianceElement A g‖ ≤ 2*‖A.cocycle g‖ := by
  rw [bottEquivarianceElement,norm_hilbertStageInclude]
  exact (norm_bottShiftDifference_le _ _).trans_eq (congrArg (fun r : ℝ => 2*r) (bottMoveOffset_diff_norm A g))

theorem tendsto_bottEquivarianceElement (g : G) :
    Tendsto (fun n => hilbertAlgebraAction A g (globalBottApproximant H n)-globalBottApproximant H n)
      atTop (𝓝 (bottEquivarianceElement A g)) := by
  let P := affineOriginStage H
  let P' := finiteAffineMove A g P
  let Q := bottMoveStage A g
  have hP : finiteAffineDim H P = 0 := pointStage_dim 0
  have hP' : finiteAffineDim H P' = 0 := finiteAffineMove_pointStage_dim A g 0
  have hm (n : ℕ) : finiteAffineMoveAlgEquiv A g P (bottFunction (bottApproximant n)) =
      bottFunction (bottApproximant n) := finiteAffineMove_bottFunction_point A g 0 _
  have he₀ (n : ℕ) : finiteAffineTransition (bottMoveStage_left A g) (bottFunction (bottApproximant n)) =
    stageAffineFunction 1 (bottOriginOffset A g) (bottFunction (bottApproximant n)) := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    rw [finiteAffineTransition_bottApproximant_zeroDim _ hP,stageAffineFunction_bottApproximant]
    rfl
  have he₁ (n : ℕ) : finiteAffineTransition (bottMoveStage_right A g) (bottFunction (bottApproximant n)) =
    stageAffineFunction 1 (bottMoveOffset A g) (bottFunction (bottApproximant n)) := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    rw [finiteAffineTransition_bottApproximant_zeroDim _ hP',stageAffineFunction_bottApproximant]
    rfl
  have he (n : ℕ) : hilbertAlgebraAction A g (globalBottApproximant H n)-globalBottApproximant H n =
    hilbertStageInclude H Q (stageAffineFunction 1 (bottMoveOffset A g) (bottFunction (bottApproximant n))-
      stageAffineFunction 1 (bottOriginOffset A g) (bottFunction (bottApproximant n))) := by
    rw [globalBottApproximant,hilbertAlgebraAction_stage,hm,← hilbertStageInclude_map H P' Q (bottMoveStage_right A g),
      ← hilbertStageInclude_map H P Q (bottMoveStage_left A g),← map_sub,he₀,he₁]
  simp_rw [he]
  exact ((Isometry.of_dist_eq (hilbertStageInclude_dist Q)).continuous.tendsto _).comp
    (tendsto_stage_shift_approximant_difference (bottMoveOffset A g) (bottOriginOffset A g))

theorem globalBottTransform_equivariance (g : G) (x : HilbertAlgebra H) :
    hilbertAlgebraAction A g ((globalBottTransform H).fst (hilbertAlgebraAction A g⁻¹ x))-
      (globalBottTransform H).fst x = bottEquivarianceElement A g*x := by
  let α := hilbertAlgebraAction A
  let F := globalBottTransform H
  let u := globalBottApproximant H
  have hu (y : HilbertAlgebra H) : Tendsto (fun n => u n*y) atTop (𝓝 (F.fst y)) :=
    StrictLimit.tendsto_left u 1 zero_le_one (norm_globalBottApproximant H) _ _ y
  have hv := ((α.continuous g).tendsto (F.fst (α g⁻¹ x))).comp (hu (α g⁻¹ x))
  have hgi : α g (α g⁻¹ x) = x := by rw [← α.mul_apply,mul_inv_cancel,α.one_apply]
  have he (n : ℕ) : α g (u n*(α g⁻¹ x)) = α g (u n)*x := by rw [map_mul,hgi]
  change Tendsto (fun n => α g (u n*(α g⁻¹ x))) atTop _ at hv
  simp_rw [he] at hv
  have hd := (tendsto_bottEquivarianceElement A g).mul_const x
  change Tendsto (fun n => (α g (u n)-u n)*x) atTop _ at hd
  simp_rw [sub_mul] at hd
  exact tendsto_nhds_unique (hv.sub (hu x)) hd

end Bost.Amenable.HigsonKasparov
