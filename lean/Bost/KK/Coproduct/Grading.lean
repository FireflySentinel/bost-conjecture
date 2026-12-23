module

public import Bost.KK.Coproduct.Representation

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (c : ∀ i, (X i).Cycle Y)

local notation "A" => GAlgebra.carrier (Obj.alg (obj X))
local notation "M" => carriers c
local notation "H" => moduleSum M
local notation "W" => equivariant (modules c)

omit [Countable ι] [Fact (IsCStar 𝕜 Y.alg.carrier)] in
theorem grade_norm (i : ι) : ‖(c i).grading‖ ≤ 1 := by
  have h : ‖(c i).grading‖ ^ 2 ≤ 1 := by
    rw [pow_two, ← CStarRing.norm_star_mul_self, (c i).grading_star, (c i).grading_square]
    exact ContinuousLinearMap.norm_id_le
  nlinarith

def grade : (H).adjointable :=
  diagonal M 1 zero_le_one (fun i => (c i).grading) (grade_norm c)

omit [Countable ι] in
theorem grade_inj (i : ι) (x : ((M) i).V) :
    (grade c).val (inj M i x) = inj M i ((c i).grading.val x) :=
  diagonal_inj M 1 zero_le_one _ (grade_norm c) i x

omit [Countable ι] in
theorem grade_star : star (grade c) = grade c := by
  apply Subtype.ext
  have he := ((H).isAdjoint_star (grade c)).unique
    (operator_adjoint M 1 zero_le_one (fun j => (c j).grading) (grade_norm c))
  rw [he]
  apply ext M
  intro i x
  rw [operator_inj, grade_inj, (c i).grading_star]

omit [Countable ι] in
theorem grade_square : grade c * grade c = 1 := by
  apply Subtype.ext
  apply ext M
  intro i x
  change (grade c).val ((grade c).val (inj M i x)) = inj M i x
  rw [grade_inj, grade_inj]
  exact congrArg (inj M i) (congrArg (fun t => t.val x) (c i).grading_square)

omit [Countable ι] in
theorem grade_equivariant (g : G) : (W).translate g (grade c) = grade c := by
  apply Subtype.ext
  apply ext M
  intro i x
  change (W).translateMap g (grade c).val (inj M i x) = _
  rw [EquivariantHilbertModule.translateMap_apply, act_inj, grade_inj, act_inj, grade_inj]
  exact congrArg (inj M i) (congrArg (fun t => t.val x) ((c i).grading_equivariant g))

theorem even (a : A) :
    (grade c).val * representation c a = representation c a * (grade c).val := by
  apply ext M
  intro i x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, representation_inj, grade_inj,
    grade_inj, representation_inj]
  exact congrArg (inj M i) (DFunLike.congr_fun
    ((c i).representation_even ((πHom X i).toHom a)) x)

variable {K : ℝ} (hK : 0 ≤ K) (hF : ∀ i, ‖(c i).operator‖ ≤ K)

def op : (H).adjointable :=
  diagonal M K hK (fun i => (c i).operator) hF

omit [Countable ι] in
theorem op_inj (i : ι) (x : ((M) i).V) :
    (op c hK hF).val (inj M i x) = inj M i ((c i).operator.val x) :=
  diagonal_inj M K hK _ hF i x

omit [Countable ι] in
theorem star_op_inj (i : ι) (x : ((M) i).V) :
    (star (op c hK hF)).val (inj M i x) = inj M i ((star (c i).operator).val x) := by
  have he := ((H).isAdjoint_star (op c hK hF)).unique
    (operator_adjoint M K hK (fun j => (c j).operator) hF)
  rw [he, operator_inj]

omit [Countable ι] in
theorem translate_inj (g : G) (i : ι) (x : ((M) i).V) :
    (W).translateMap g (op c hK hF).val (inj M i x) =
      inj M i ((c i).E.translateMap g (c i).operator.val x) := by
  rw [EquivariantHilbertModule.translateMap_apply, act_inj, op_inj, act_inj]
  rfl

omit [Countable ι] in
theorem op_odd : grade c * op c hK hF = -(op c hK hF * grade c) := by
  apply Subtype.ext
  apply ext M
  intro i x
  change (grade c).val ((op c hK hF).val (inj M i x)) =
    -((op c hK hF).val ((grade c).val (inj M i x)))
  rw [op_inj, grade_inj, grade_inj, op_inj, ← map_neg]
  exact congrArg (inj M i) (congrArg (fun t => t.val x) (c i).operator_odd)

end Bost.KK.Coproduct
