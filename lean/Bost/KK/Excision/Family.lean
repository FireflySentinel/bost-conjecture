module

public import Bost.KK.Excision.Field

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace Filter
open scoped ZeroAtInfty BoundedContinuousFunction Matrix.Norms.L2Operator Topology

namespace Bost.KK.Excision.Family

open Analytic Statement Criterion Criterion.Universal BottTensor Suspension BottCycle

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B C : Obj.{u} ℂ G}
  {N : EquivariantHilbertModule.{u} B.alg.action}

local notation "H" => EuclideanSpace ℂ (Fin 2 × Fin 8)
local notation "A" => B.alg.carrier
local notation "K₀" => EquivariantHilbertModule.hilbert N
local notation "L" => HilbertTensor.hilb (𝕜 := ℂ) K₀ H
local notation "J₀" => openCube 8
local notation "Q₀" => c0Module (And.left (And.right B.admissible)) L J₀

local instance cycleCStar : Fact (IsCStar ℂ A) := ⟨B.admissible.2.1⟩

local instance cycleTensorStar : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

local instance cycleFieldStar : StarRing (Q₀).adjointable := Suspension.c0Module_starRing _ _ _

theorem rep_star (r : Rep (C := C) N) (c : C.alg.carrier) :
    (Q₀).IsAdjoint (field (r.op c)) (field (r.op (star c))) :=
  isAdjoint_field B.admissible.2.1 fun x => by
    change (L).IsAdjoint (coeff N (r.φ x c)).val (coeff N (r.φ x (star c))).val
    rw [map_star, map_star]
    exact (L).isAdjoint_star _

theorem rep_bound (r : Rep (C := C) N) (c : C.alg.carrier) : ‖r.hom c‖ ≤ ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun v => ?_
  refine (BoundedContinuousFunction.norm_le
    (mul_nonneg (norm_nonneg c) (norm_nonneg v))).mpr fun x => ?_
  change ‖(coeff N (r.φ x c)).val (v x)‖ ≤ ‖c‖ * ‖v‖
  exact ((coeff N (r.φ x c)).val.le_opNorm (v x)).trans
    (mul_le_mul ((coeff_norm_le N _).trans (r.norm_le x c)) (norm_apply_le v x) (norm_nonneg _)
      (norm_nonneg _))

theorem rep_even (r : Rep (C := C) N) (c : C.alg.carrier) :
    (grading N).val * r.hom c = r.hom c * (grading N).val := by
  refine ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => ?_
  exact congrArg (fun T : (L).adjointable => T.val (v x))
    (matrix_coeff N (BottMatrix.parity ℂ) (r.φ x c))

theorem rep_equivariant (r : Rep (C := C) N) (g : G) (c : C.alg.carrier) :
    (moduleE N).translateMap g (r.hom c) = r.hom (C.alg.action g c) := by
  refine ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => ?_
  change (tensorN N).act g ((coeff N (r.φ x c)).val ((tensorN N).act g⁻¹ (v x))) =
    (coeff N (r.φ x (C.alg.action g c))).val (v x)
  rw [act_coeff N g (r.φ x c) (r.φ x (C.alg.action g c)) (r.equivariant x g c),
    ← (tensorN N).act_mul, mul_inv_cancel, (tensorN N).act_one]

theorem operator_odd (F : Op N) :
    grading N * F.operator = -(F.operator * grading N) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => ?_)
  exact congrArg (fun T : (L).adjointable => T.val (v x)) (F.odd x)

theorem operator_invariant (F : Op N) (g : G) :
    (moduleE N).translateMap g F.operator.val = F.operator.val := by
  refine ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => ?_
  change (tensorN N).act g ((F.F x).val ((tensorN N).act g⁻¹ (v x))) = (F.F x).val (v x)
  rw [F.equivariant, ← (tensorN N).act_mul, mul_inv_cancel, (tensorN N).act_one]

theorem grading_invariant (g : G) : (moduleE N).translate g (grading N) = grading N := by
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => ?_)
  change (tensorN N).act g ((matrixAmp N (BottMatrix.parity ℂ)).val
    ((tensorN N).act g⁻¹ (v x))) = (matrixAmp N (BottMatrix.parity ℂ)).val (v x)
  rw [act_matrix, ← (tensorN N).act_mul, mul_inv_cancel, (tensorN N).act_one]

theorem commutator_compact (r : Rep (C := C) N) (F : Op N) (h : Compatible r F)
    (c : C.alg.carrier) :
    F.operator.val * r.hom c - r.hom c * F.operator.val ∈ (Q₀).compactOperators :=
  field_compact_of (B := B) (N := N) _
    (((continuous_subtype_val.comp F.continuous).mul
        ((coeffCLM N).continuous.comp (r.continuous c))).sub
      (((coeffCLM N).continuous.comp (r.continuous c)).mul
        (continuous_subtype_val.comp F.continuous)))
    (h.commutator_zero c) (fun x => h.commutator_compact x c) _ fun _ _ => rfl

theorem square_compact (r : Rep (C := C) N) (F : Op N) (h : Compatible r F)
    (c : C.alg.carrier) :
    (F.operator.val * F.operator.val - 1) * r.hom c ∈ (Q₀).compactOperators :=
  field_compact_of (B := B) (N := N) _
    ((((continuous_subtype_val.comp F.continuous).mul
        (continuous_subtype_val.comp F.continuous)).sub continuous_const).mul
      ((coeffCLM N).continuous.comp (r.continuous c)))
    (h.square_zero c) (fun x => h.square_compact x c) _ fun _ _ => rfl

theorem adjoint_compact (r : Rep (C := C) N) (F : Op N) (c : C.alg.carrier) :
    (F.operator.val - (star F.operator).val) * r.hom c ∈ (Q₀).compactOperators := by
  rw [F.operator_star, sub_self, zero_mul]
  exact Submodule.zero_mem _

theorem equivariance_compact (r : Rep (C := C) N) (F : Op N) (g : G) (c : C.alg.carrier) :
    ((moduleE N).translateMap g F.operator.val - F.operator.val) * r.hom c ∈
      (Q₀).compactOperators := by
  rw [operator_invariant, sub_self, zero_mul]
  exact Submodule.zero_mem _

theorem continuous_defect (r : Rep (C := C) N) (F : Op N) (c : C.alg.carrier) :
    Continuous fun g : G =>
      ((moduleE N).translateMap g F.operator.val - F.operator.val) * r.hom c := by
  have e : (fun g : G => ((moduleE N).translateMap g F.operator.val - F.operator.val) *
      r.hom c) = fun _ => 0 := funext fun g => by rw [operator_invariant, sub_self, zero_mul]
  rw [e]
  exact continuous_const

variable [N.StronglyContinuous] [SeparableSpace N.hilbert.V]

def cycle (r : Rep (C := C) N) (F : Op N) (h : Compatible r F) : C.Cycle (B.suspN 8) where
  E := moduleE N
  countablyGenerated :=
    Suspension.countablyGenerated B.admissible.2.1 (tensor_countablyGenerated N)
  grading := grading N
  grading_star := grading_star N
  grading_square := grading_square N
  grading_equivariant := grading_invariant
  representation := r.hom
  representation_star := rep_star r
  representation_bound := rep_bound r
  representation_even := rep_even r
  representation_equivariant := rep_equivariant r
  operator := F.operator
  operator_odd := operator_odd F
  compact_commutator := commutator_compact r F h
  compact_square := square_compact r F h
  compact_adjoint := adjoint_compact r F
  compact_equivariance := equivariance_compact r F
  continuous_domain := inferInstanceAs C.alg.action.StronglyContinuous
  continuous_codomain := (B.suspN 8).continuous
  continuous_module := inferInstance
  continuous_equivariance_defect := continuous_defect r F

theorem cycle_star (r : Rep (C := C) N) (F : Op N) (h : Compatible r F) :
    star (cycle r F h).operator = (cycle r F h).operator := F.operator_star

end Bost.KK.Excision.Family
