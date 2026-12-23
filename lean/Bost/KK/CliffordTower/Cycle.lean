module

public import Bost.KK.CliffordTower.Basic
public import Bost.KK.BottScalarCycle
public import Bost.KK.CliffordNull

@[expose] public section

noncomputable section
open TopologicalSpace Filter Topology Set ContinuousLinearMap CategoryTheory
open scoped BoundedContinuousFunction Matrix.Norms.L2Operator InnerProductSpace

namespace Bost.KK.CliffordTower

open Analytic Statement Factorization.Kernel BottScalarCycle BottTensor Criterion.Universal

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

structure Frame (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ) where
  grading : Matrix κ κ ℝ
  gen : Fin n → Matrix κ κ ℝ
  star_grading : star grading = grading
  grading_square : grading * grading = 1
  star_gen (i : Fin n) : star (gen i) = gen i
  anti_grading (i : Fin n) : grading * gen i = -(gen i * grading)
  anti (i j : Fin n) : gen i * gen j + gen j * gen i = if i = j then 2 else 0

variable {G : Type v} [Group G] [TopologicalSpace G]

section Module

variable (Y : Obj.{u} ℝ G) (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ]

abbrev Coord := EuclideanSpace ℝ κ

def point : Coord κ := EuclideanSpace.single (Classical.arbitrary κ) 1

theorem norm_point : ‖point κ‖ = 1 := by simp [point]

abbrev tmodule : EquivariantHilbertModule Y.alg.action :=
  BottScalarCycle.tensorModule Y (Coord κ) (point κ) (norm_point κ)

abbrev thilb : HilbertModule ℝ Y.alg.carrier := HilbertTensor.hilb (𝕜 := ℝ) (Self Y) (Coord κ)

local instance : Fact (IsCStar ℝ Y.alg.carrier) := ⟨Y.admissible.2.1⟩

local instance : StarRing (thilb Y κ).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (thilb Y κ)

local instance : StarRing (Self Y).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (Self Y)

def matrixOp : Matrix κ κ ℝ →⋆ₐ[ℝ] (Coord κ →L[ℝ] Coord κ) :=
  (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℝ)).toStarAlgHom

def amp : Matrix κ κ ℝ →⋆ₐ[ℝ] (thilb Y κ).adjointable :=
  (BottScalarCycle.ampHom Y (Coord κ)).comp (matrixOp κ)

def lift : (Self Y).adjointable →⋆ₐ[ℝ] (thilb Y κ).adjointable :=
  coeffAmp (Coord κ) Y.alg.carrier (Self Y)

abbrev tm (w : Coord κ) (z : Y.alg.carrier) : (thilb Y κ).V :=
  HilbertTensor.tmul (Self Y) (Coord κ) w z

variable {Y κ}

omit [Nonempty κ] in
theorem amp_tm (m : Matrix κ κ ℝ) (w : Coord κ) (z : Y.alg.carrier) :
    (amp Y κ m).val (tm Y κ w z) = tm Y κ (matrixOp κ m w) z :=
  BottScalarCycle.matrixAmp_tmul Y (Coord κ) (matrixOp κ m) w z

omit [DecidableEq κ] [Nonempty κ] in
theorem lift_tm (T : (Self Y).adjointable) (w : Coord κ) (z : Y.alg.carrier) :
    (lift Y κ T).val (tm Y κ w z) = tm Y κ w (T.val z) :=
  coeffAmp_tmul (Coord κ) Y.alg.carrier (Self Y) T w z

omit [Nonempty κ] in
theorem amp_lift_comm (m : Matrix κ κ ℝ) (T : (Self Y).adjointable) :
    amp Y κ m * lift Y κ T = lift Y κ T * amp Y κ m := by
  apply Subtype.ext
  apply HilbertTensor.ext_tmul (Self Y) (Coord κ)
  intro w z
  change (amp Y κ m).val ((lift Y κ T).val (tm Y κ w z)) =
    (lift Y κ T).val ((amp Y κ m).val (tm Y κ w z))
  rw [lift_tm, amp_tm, amp_tm, lift_tm]

theorem act_tm (g : G) (w : Coord κ) (z : Y.alg.carrier) :
    (tmodule Y κ).act g (tm Y κ w z) = tm Y κ w (Y.alg.action g z) :=
  BottScalarCycle.tensor_act_tmul Y (Coord κ) (point κ) (norm_point κ) g w z

theorem lift_act (g : G) (T T' : (Self Y).adjointable)
    (h : ∀ z : Y.alg.carrier, Y.alg.action g (T.val z) = T'.val (Y.alg.action g z))
    (x : (thilb Y κ).V) :
    (tmodule Y κ).act g ((lift Y κ T).val x) = (lift Y κ T').val ((tmodule Y κ).act g x) := by
  let actMap := ((tmodule Y κ).act g).toLinearIsometry.toContinuousLinearMap
  have he : actMap.comp (lift Y κ T).val = (lift Y κ T').val.comp actMap := by
    apply HilbertTensor.ext_tmul (Self Y) (Coord κ)
    intro w z
    change (tmodule Y κ).act g ((lift Y κ T).val (tm Y κ w z)) =
      (lift Y κ T').val ((tmodule Y κ).act g (tm Y κ w z))
    rw [lift_tm, act_tm, act_tm, lift_tm]
    exact congrArg (tm Y κ w) (h z)
  exact DFunLike.congr_fun he x

theorem amp_act (g : G) (m : Matrix κ κ ℝ) (x : (thilb Y κ).V) :
    (tmodule Y κ).act g ((amp Y κ m).val x) = (amp Y κ m).val ((tmodule Y κ).act g x) :=
  BottScalarCycle.matrixAmp_act Y (Coord κ) (point κ) (norm_point κ) g (matrixOp κ m) x

omit [DecidableEq κ] [Nonempty κ] in
theorem lift_fullLeft_compact (b : Y.alg.carrier) :
    (lift Y κ (fullLeftHom Y b)).val ∈ (thilb Y κ).compactOperators := by
  have hid : IsCompactOperator (1 : Coord κ →L[ℝ] Coord κ) :=
    ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, Metric.closedBall_mem_nhds _ one_pos⟩
  have h := scalarCoeffAmpCompact (Coord κ) Y.alg.carrier (Self Y) 1
    (compactOperator_mem_scalar (Coord κ) 1 hid) (fullLeftHom Y b)
    (selfLeft_mem_compact (RealCStar.mem_closure_span_mul_star_rclike Y.admissible.2.1 b))
  rw [map_one] at h
  change 1 * (lift Y κ (fullLeftHom Y b)).val ∈ (thilb Y κ).compactOperators at h
  rwa [one_mul] at h

end Module

variable {X : Obj.{u} ℝ G} (T : Tower X) {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {n : ℕ} (F : Frame κ n) (m : Fin n → (T.E →ᵇ ℝ))

local instance : Fact (IsCStar ℝ T.Z.alg.carrier) := ⟨T.Z.admissible.2.1⟩

local instance : StarRing (thilb T.Z κ).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (thilb T.Z κ)

local instance : StarRing (Self T.Z).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (Self T.Z)

def operator : (thilb T.Z κ).adjointable :=
  ∑ i, amp T.Z κ (F.gen i) * lift T.Z κ (T.mult (m i))

def repAdj : X.alg.carrier →ₙₐ[ℝ] (thilb T.Z κ).adjointable :=
  (lift T.Z κ).toNonUnitalAlgHom.comp T.rep

def representation : X.alg.carrier →ₙₐ[ℝ] ((thilb T.Z κ).V →L[ℝ] (thilb T.Z κ).V) where
  toFun a := (repAdj T a : (thilb T.Z κ).adjointable).val
  map_smul' r a := by
    change (repAdj (κ := κ) T (r • a)).val = r • (repAdj (κ := κ) T a).val
    rw [map_smul]
    rfl
  map_zero' := by
    change (repAdj (κ := κ) T 0).val = 0
    rw [map_zero]
    rfl
  map_add' a b := by
    change (repAdj (κ := κ) T (a + b)).val = (repAdj (κ := κ) T a).val + (repAdj (κ := κ) T b).val
    rw [map_add]
    rfl
  map_mul' a b := by
    change (repAdj (κ := κ) T (a * b)).val = (repAdj (κ := κ) T a).val * (repAdj (κ := κ) T b).val
    rw [map_mul]
    rfl

omit [Nonempty κ] in
theorem operator_tm (w : Coord κ) (z : T.Z.alg.carrier) :
    (operator T F m).val (tm T.Z κ w z) =
      ∑ i, tm T.Z κ (matrixOp κ (F.gen i) w) ((T.mult (m i)).val z) := by
  change (thilb T.Z κ).adjointable.val (operator T F m) (tm T.Z κ w z) = _
  rw [operator, map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (amp T.Z κ (F.gen i)).val ((lift T.Z κ (T.mult (m i))).val (tm T.Z κ w z)) = _
  rw [lift_tm, amp_tm]

omit [DecidableEq κ] [Nonempty κ] in
theorem representation_tm (a : X.alg.carrier) (w : Coord κ) (z : T.Z.alg.carrier) :
    representation (κ := κ) T a (tm T.Z κ w z) = tm T.Z κ w ((T.rep a).val z) :=
  lift_tm (T.rep a) w z

theorem star_mult (φ : T.E →ᵇ ℝ) : star (T.mult φ) = T.mult φ :=
  Subtype.ext (((Self T.Z).isAdjoint_star (T.mult φ)).unique (T.mult_isAdjoint φ))

theorem star_rep (a : X.alg.carrier) : T.rep (star a) = star (T.rep a) :=
  Subtype.ext ((T.rep_isAdjoint a).unique ((Self T.Z).isAdjoint_star (T.rep a)))

omit [Nonempty κ] in
theorem star_amp_gen (i : Fin n) : star (amp T.Z κ (F.gen i)) = amp T.Z κ (F.gen i) := by
  rw [← map_star, F.star_gen]

omit [DecidableEq κ] [Nonempty κ] in
theorem star_lift_mult (φ : T.E →ᵇ ℝ) : star (lift T.Z κ (T.mult φ)) = lift T.Z κ (T.mult φ) := by
  rw [← map_star, star_mult]

omit [Nonempty κ] in
theorem star_operator : star (operator T F m) = operator T F m := by
  rw [operator, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul, star_amp_gen, star_lift_mult, amp_lift_comm]

omit [Nonempty κ] in
theorem grading_operator :
    amp T.Z κ F.grading * operator T F m = -(operator T F m * amp T.Z κ F.grading) := by
  rw [operator, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← map_mul, F.anti_grading, map_neg, map_mul, neg_mul, mul_assoc, mul_assoc,
    amp_lift_comm]

omit [Nonempty κ] in
theorem operator_rep (a : X.alg.carrier) :
    operator T F m * repAdj T a = repAdj T a * operator T F m := by
  change operator T F m * lift T.Z κ (T.rep a) = lift T.Z κ (T.rep a) * operator T F m
  rw [operator, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← map_mul, T.mult_rep, map_mul, ← mul_assoc, amp_lift_comm, mul_assoc]

omit [Nonempty κ] in
theorem operator_square :
    operator T F m * operator T F m = lift T.Z κ (T.mult (∑ i, m i * m i)) := by
  have hc (i j : Fin n) : T.mult (m i) * T.mult (m j) = T.mult (m j) * T.mult (m i) := by
    rw [← map_mul, ← map_mul, mul_comm]
  have hterm (i j : Fin n) : amp T.Z κ (F.gen i) * lift T.Z κ (T.mult (m i)) *
      (amp T.Z κ (F.gen j) * lift T.Z κ (T.mult (m j))) =
      amp T.Z κ (F.gen i * F.gen j) * lift T.Z κ (T.mult (m i) * T.mult (m j)) := by
    rw [mul_assoc, ← mul_assoc (lift T.Z κ _), ← amp_lift_comm, mul_assoc, ← mul_assoc, ← map_mul,
      ← map_mul]
  have hsq : operator T F m * operator T F m =
      ∑ i, ∑ j, amp T.Z κ (F.gen i * F.gen j) * lift T.Z κ (T.mult (m i) * T.mult (m j)) := by
    rw [operator, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
  have hswap : operator T F m * operator T F m =
      ∑ i, ∑ j, amp T.Z κ (F.gen j * F.gen i) * lift T.Z κ (T.mult (m i) * T.mult (m j)) := by
    rw [hsq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hc]
  have h2 : (2 : ℝ) • (operator T F m * operator T F m) =
      (2 : ℝ) • lift T.Z κ (T.mult (∑ i, m i * m i)) := by
    have h : (2 : ℝ) • (operator T F m * operator T F m) =
        ∑ i, ∑ j, amp T.Z κ (F.gen i * F.gen j + F.gen j * F.gen i) *
          lift T.Z κ (T.mult (m i) * T.mult (m j)) := by
      rw [two_smul]
      nth_rw 1 [hsq]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_add (amp T.Z κ), add_mul]
    have hdiag (i : Fin n) : ∑ j, amp T.Z κ (F.gen i * F.gen j + F.gen j * F.gen i) *
        lift T.Z κ (T.mult (m i) * T.mult (m j)) =
        (2 : ℝ) • lift T.Z κ (T.mult (m i * m i)) := by
      rw [Finset.sum_eq_single i]
      · rw [F.anti, ite_eq_left rfl, map_ofNat, ← map_mul, two_smul, two_mul]
      · intro j _ hj
        rw [F.anti, ite_eq_right hj.symm, map_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [h, map_sum, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => hdiag i
  exact smul_right_injective _ (two_ne_zero' ℝ) h2

def cycle (hm : Tendsto (1 - ∑ i, m i * m i : T.E →ᵇ ℝ) (cocompact T.E) (𝓝 0)) : X.Cycle T.Z where
  E := tmodule T.Z κ
  countablyGenerated := BottScalarCycle.tensor_countablyGenerated T.Z (Coord κ)
  grading := amp T.Z κ F.grading
  grading_star := by
    change star (amp T.Z κ F.grading) = amp T.Z κ F.grading
    rw [← map_star, F.star_grading]
  grading_square := by rw [← map_mul, F.grading_square, map_one]
  grading_equivariant g :=
    BottScalarCycle.amp_equivariant T.Z (Coord κ) (point κ) (norm_point κ) g (matrixOp κ F.grading)
  representation := representation T
  representation_star a := by
    change (thilb T.Z κ).IsAdjoint (lift T.Z κ (T.rep a)).val (lift T.Z κ (T.rep (star a))).val
    rw [star_rep, map_star]
    exact (thilb T.Z κ).isAdjoint_star _
  representation_bound a :=
    (coeffAmp_norm_le (Coord κ) T.Z.alg.carrier (Self T.Z) (T.rep a)).trans (T.rep_norm a)
  representation_even a := congrArg Subtype.val (amp_lift_comm F.grading (T.rep a))
  representation_equivariant g a := by
    refine ContinuousLinearMap.ext fun x => ?_
    change (tmodule T.Z κ).act g ((lift T.Z κ (T.rep a)).val ((tmodule T.Z κ).act g⁻¹ x)) =
      (lift T.Z κ (T.rep (X.alg.action g a))).val x
    rw [lift_act g (T.rep a) (T.rep (X.alg.action g a)) (T.rep_act g a),
      ← (tmodule T.Z κ).act_mul, mul_inv_cancel, (tmodule T.Z κ).act_one]
  operator := operator T F m
  operator_odd := grading_operator T F m
  compact_commutator a := by
    have h : (operator T F m).val * representation T a =
        representation T a * (operator T F m).val :=
      congrArg Subtype.val (operator_rep T F m a)
    rw [h, sub_self]
    exact Submodule.zero_mem _
  compact_square a := by
    obtain ⟨z, hz⟩ := T.compact _ hm a
    have hr : T.mult (1 - ∑ i, m i * m i) * T.rep a = fullLeftHom T.Z z :=
      Subtype.ext (ContinuousLinearMap.ext hz)
    have h : (operator T F m * operator T F m - 1) * repAdj T a =
        -lift T.Z κ (fullLeftHom T.Z z) := by
      change (operator T F m * operator T F m - 1) * lift T.Z κ (T.rep a) = _
      rw [operator_square, ← hr, ← map_one (lift T.Z κ), ← map_sub (lift T.Z κ), ← map_mul,
        ← map_neg (lift T.Z κ)]
      refine congrArg (lift T.Z κ) ?_
      rw [map_sub T.mult, map_one T.mult, sub_mul, sub_mul, neg_sub]
    have h' : ((operator T F m).val * (operator T F m).val - 1) * representation T a =
        -(lift T.Z κ (fullLeftHom T.Z z)).val := congrArg Subtype.val h
    rw [h']
    exact Submodule.neg_mem _ (lift_fullLeft_compact z)
  compact_adjoint a := by
    rw [star_operator, sub_self, zero_mul]
    exact Submodule.zero_mem _
  compact_equivariance g a := by
    rw [translate_operator, sub_self, zero_mul]
    exact Submodule.zero_mem _
  continuous_domain := inferInstanceAs X.alg.action.StronglyContinuous
  continuous_codomain := T.Z.continuous
  continuous_module := inferInstance
  continuous_equivariance_defect a := by
    have e : (fun g : G => ((tmodule T.Z κ).translateMap g (operator T F m).val -
        (operator T F m).val) * representation T a) = fun _ => 0 := by
      funext g
      rw [translate_operator, sub_self, zero_mul]
    rw [e]
    exact continuous_const
where
  translate_operator (g : G) :
      (tmodule T.Z κ).translateMap g (operator T F m).val = (operator T F m).val := by
    have hop (x : (thilb T.Z κ).V) : (tmodule T.Z κ).act g ((operator T F m).val x) =
        (operator T F m).val ((tmodule T.Z κ).act g x) := by
      have hsum (y : (thilb T.Z κ).V) : (operator T F m).val y =
          ∑ i, (amp T.Z κ (F.gen i)).val ((lift T.Z κ (T.mult (m i))).val y) := by
        change (thilb T.Z κ).adjointable.val (operator T F m) y = _
        rw [operator, map_sum, _root_.sum_apply]
        rfl
      rw [hsum, hsum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [amp_act, lift_act g (T.mult (m i)) (T.mult (m i))
        (fun z => (T.mult_act (m i) g z).symm)]
    refine ContinuousLinearMap.ext fun x => ?_
    change (tmodule T.Z κ).act g ((operator T F m).val ((tmodule T.Z κ).act g⁻¹ x)) =
      (operator T F m).val x
    rw [hop, ← (tmodule T.Z κ).act_mul, mul_inv_cancel, (tmodule T.Z κ).act_one]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem cls_cycle_eq_zero (hm : Tendsto (1 - ∑ i, m i * m i : T.E →ᵇ ℝ) (cocompact T.E) (𝓝 0))
    (S : Matrix κ κ ℝ) (hS : star S = S) (hsq : S * S = 1)
    (hgr : F.grading * S = -(S * F.grading)) (hgen : ∀ i, F.gen i * S + S * F.gen i = 0) :
    cls (cycle T F m hm) = 0 := by
  refine cls_eq_zero_of_anticommuting_symmetry (cycle T F m hm) (amp T.Z κ S) ?_ ?_ ?_ ?_ ?_ ?_
  · change amp T.Z κ F.grading * amp T.Z κ S = -(amp T.Z κ S * amp T.Z κ F.grading)
    rw [← map_mul, hgr, map_neg, map_mul]
  · change star (amp T.Z κ S) = amp T.Z κ S
    rw [← map_star, hS]
  · change amp T.Z κ S * amp T.Z κ S = 1
    rw [← map_mul, hsq, map_one]
  · exact fun a => congrArg Subtype.val (amp_lift_comm S (T.rep a))
  · exact fun g => congrArg Subtype.val
      (BottScalarCycle.amp_equivariant T.Z (Coord κ) (point κ) (norm_point κ) g (matrixOp κ S))
  · change operator T F m * amp T.Z κ S + amp T.Z κ S * operator T F m = 0
    rw [operator, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_assoc, ← amp_lift_comm, ← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul,
      ← map_add, hgen, map_zero, zero_mul]

end Bost.KK.CliffordTower
