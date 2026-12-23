module

public import Bost.KK.CliffordTower.Connection

@[expose] public section

noncomputable section
open TopologicalSpace Filter Topology Set ContinuousLinearMap CategoryTheory
open scoped ZeroAtInfty BoundedContinuousFunction Matrix.Norms.L2Operator InnerProductSpace
  Kronecker

namespace Bost.KK.CliffordTower

open Analytic Statement Factorization.Kernel BottScalarCycle BottTensor Criterion.Universal
  Suspension

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]

section Product

variable {X : Obj.{u} ℝ G} (T : Tower X) {κ κ₂ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype κ₂] [DecidableEq κ₂] [Nonempty κ₂] {n : ℕ} (F : Frame κ n) (F₂ : Frame κ₂ 1)
  (m : Fin n → (T.E →ᵇ ℝ)) (w : Fin 1 → ((base T.Z).step.E →ᵇ ℝ))
  (M : Fin (n + 1) → (T.E × ℝ →ᵇ ℝ))

local notation "B" => T.Z.alg.carrier
local instance : Fact (IsCStar ℝ T.Z.alg.carrier) := ⟨T.Z.admissible.2.1⟩

local instance : Fact (IsCStar ℝ T.Z.susp.alg.carrier) := ⟨T.Z.susp.admissible.2.1⟩

local instance : StarRing (thilb T.Z.susp (κ × κ₂)).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable
    (thilb T.Z.susp (κ × κ₂))

local instance : StarRing (Self T.Z.susp).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (Self T.Z.susp)

variable (hm : Tendsto (1 - ∑ i, m i * m i : T.E →ᵇ ℝ) (cocompact T.E) (𝓝 0))
  (hw : Tendsto (1 - ∑ i, w i * w i : (base T.Z).step.E →ᵇ ℝ)
    (cocompact (base T.Z).step.E) (𝓝 0))
  (hM : Tendsto (1 - ∑ i, M i * M i : T.E × ℝ →ᵇ ℝ) (cocompact (T.E × ℝ)) (𝓝 0))
  (hin : ∀ i : Fin n, Decays T (M i.castSucc))
  (hout : Decays T (outer T w - M (Fin.last n)))
  (q : T.E × ℝ →ᵇ ℝ) (hq : ∑ i : Fin n, inner T m i * M i.castSucc = q * q)
local notation "c₁" => cycle T F m hm
set_option quotPrecheck false in
local notation "c₂" => cycle (base T.Z).step F₂ w hw
local notation "c₃" => cycle T.step (F.product F₂) M hM

def lifted : (thilb T.Z.susp (κ × κ₂)).adjointable :=
  ∑ i : Fin n, amp T.Z.susp (κ × κ₂) ((F.product F₂).gen i.castSucc) *
    lift T.Z.susp (κ × κ₂) (T.stepMult (inner T m i))

theorem lifted_Tmap (x : (thilb T.Z κ).V) (y : (thilb T.Z.susp κ₂).V) :
    (lifted T F F₂ m).val (Tmap T x y) = Tmap T ((c₁).operator.val x) y := by
  have h : (lifted T F F₂ m).val.comp ((Tmap T).flip y) =
      ((Tmap T).flip y).comp (c₁).operator.val := by
    refine ext_dense fun v z => ?_
    have h' : (lifted T F F₂ m).val.comp (Tmap T (tm T.Z κ v z)) =
        Tmap T ((c₁).operator.val (tm T.Z κ v z)) := by
      refine ext_dense fun u f => ?_
      have h₁ : (c₁).operator.val (tm T.Z κ v z) =
          ∑ i, tm T.Z κ (matrixOp κ (F.gen i) v) ((T.mult (m i)).val z) :=
        operator_tm T F m v z
      change (lifted T F F₂ m).val (Tmap T (tm T.Z κ v z) (tm T.Z.susp κ₂ u f)) =
        Tmap T ((c₁).operator.val (tm T.Z κ v z)) (tm T.Z.susp κ₂ u f)
      rw [h₁, map_sum, _root_.sum_apply, Tmap_tm]
      change (thilb T.Z.susp (κ × κ₂)).adjointable.val (lifted T F F₂ m) _ = _
      rw [lifted, map_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (amp T.Z.susp (κ × κ₂) ((F.product F₂).gen i.castSucc)).val
        ((lift T.Z.susp (κ × κ₂) (T.stepMult (inner T m i))).val
          (tm T.Z.susp (κ × κ₂) (cross v u) (inc T z f))) = _
      have hg : (F.product F₂).gen i.castSucc = F.gen i ⊗ₖ 1 := by simp [Frame.product]
      rw [lift_tm, amp_tm, hg, matrixOp_cross, map_one, Tmap_tm]
      refine congrArg (tm T.Z.susp (κ × κ₂) (cross (matrixOp κ (F.gen i) v) u))
        (ZeroAtInftyContinuousMap.ext fun t => ?_)
      exact (T.mult_isAdjoint (m i)).rightLinear z (values T f t)
    exact DFunLike.congr_fun h' y
  exact DFunLike.congr_fun h x

omit [Nonempty κ] [Nonempty κ₂] in
include hq in
theorem anticommutator :
    lifted T F F₂ m * fullOp T F F₂ M + fullOp T F F₂ M * lifted T F F₂ m =
      (2 : ℝ) • lift T.Z.susp (κ × κ₂) (T.stepMult (q * q)) := by
  let P := F.product F₂
  let a (i : Fin n) := T.stepMult (inner T m i)
  let b (k : Fin (n + 1)) := T.stepMult (M k)
  have hc (i : Fin n) (k : Fin (n + 1)) : b k * a i = a i * b k := by
    change T.stepMult (M k) * T.stepMult (inner T m i) =
      T.stepMult (inner T m i) * T.stepMult (M k)
    rw [← map_mul, ← map_mul]
    exact congrArg T.stepMult (mul_comm (M k) (inner T m i))
  have hmul (E E' : Matrix (κ × κ₂) (κ × κ₂) ℝ) (S S' : (Self T.Z.susp).adjointable) :
      amp T.Z.susp (κ × κ₂) E * lift T.Z.susp (κ × κ₂) S * (amp T.Z.susp (κ × κ₂) E' * lift T.Z.susp (κ × κ₂) S') =
        amp T.Z.susp (κ × κ₂) (E * E') * lift T.Z.susp (κ × κ₂) (S * S') := by
    rw [mul_assoc, ← mul_assoc (lift T.Z.susp (κ × κ₂) S), ← amp_lift_comm, mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul]
  have hterm (i : Fin n) (k : Fin (n + 1)) :
      amp T.Z.susp (κ × κ₂) (P.gen i.castSucc) * lift T.Z.susp (κ × κ₂) (a i) *
          (amp T.Z.susp (κ × κ₂) (P.gen k) * lift T.Z.susp (κ × κ₂) (b k)) +
        amp T.Z.susp (κ × κ₂) (P.gen k) * lift T.Z.susp (κ × κ₂) (b k) *
          (amp T.Z.susp (κ × κ₂) (P.gen i.castSucc) * lift T.Z.susp (κ × κ₂) (a i)) =
      amp T.Z.susp (κ × κ₂) (if i.castSucc = k then 2 else 0) * lift T.Z.susp (κ × κ₂) (a i * b k) := by
    rw [hmul, hmul, hc, ← add_mul, ← map_add, P.anti]
  have hdiag (i : Fin n) : ∑ k, amp T.Z.susp (κ × κ₂) (if i.castSucc = k then 2 else 0) *
        lift T.Z.susp (κ × κ₂) (a i * b k) =
      (2 : ℝ) • lift T.Z.susp (κ × κ₂) (a i * b i.castSucc) := by
    rw [Finset.sum_eq_single i.castSucc]
    · rw [ite_eq_left rfl, map_ofNat, two_smul, two_mul]
    · intro k _ hk
      rw [ite_eq_right hk.symm, map_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hsum : ∑ i : Fin n, a i * b i.castSucc = T.stepMult (q * q) := by
    rw [← hq, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_mul T.stepMult _ _).symm
  have h : lifted T F F₂ m * fullOp T F F₂ M + fullOp T F F₂ M * lifted T F F₂ m =
      ∑ i : Fin n, (2 : ℝ) • lift T.Z.susp (κ × κ₂) (a i * b i.castSucc) := by
    change (∑ i : Fin n, amp T.Z.susp (κ × κ₂) (P.gen i.castSucc) * lift T.Z.susp (κ × κ₂) (a i)) *
        (∑ k, amp T.Z.susp (κ × κ₂) (P.gen k) * lift T.Z.susp (κ × κ₂) (b k)) +
      (∑ k, amp T.Z.susp (κ × κ₂) (P.gen k) * lift T.Z.susp (κ × κ₂) (b k)) *
        (∑ i : Fin n, amp T.Z.susp (κ × κ₂) (P.gen i.castSucc) * lift T.Z.susp (κ × κ₂) (a i)) = _
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ (α := Fin (n+1))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun k _ => hterm i k).trans (hdiag i)
  rw [h, ← Finset.smul_sum, ← map_sum, hsum]

omit [Nonempty κ] [Nonempty κ₂] in
include hq in
theorem positive (a : X.alg.carrier) :
    Analytic.KasparovCycle.IsPositiveOperator (M := thilb T.Z.susp (κ × κ₂))
      ((fullRep T a).val *
          ((lifted T F F₂ m).val * (fullOp T F F₂ M).val +
            (fullOp T F F₂ M).val * (lifted T F F₂ m).val) *
          (fullRep (κ := κ) (κ₂ := κ₂) T (star a)).val + 0) := by
  let r : T.E × ℝ →ᵇ ℝ := Real.sqrt 2 • q
  let Y : (thilb T.Z.susp (κ × κ₂)).adjointable :=
    fullRep T a * lift T.Z.susp (κ × κ₂) (T.stepMult r)
  have hr : r * r = (2 : ℝ) • (q * q) := by
    rw [smul_mul_smul_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hstar : star Y = lift T.Z.susp (κ × κ₂) (T.stepMult r) * fullRep T (star a) := by
    have h₁ : star (lift T.Z.susp (κ × κ₂) (T.stepMult r)) = lift T.Z.susp (κ × κ₂) (T.stepMult r) :=
      star_lift_mult T.step r
    have h₂ : star (fullRep (κ := κ) (κ₂ := κ₂) T a) = fullRep T (star a) :=
      ((congrArg (lift T.Z.susp (κ × κ₂)) (star_rep T.step a)).trans
        (map_star (lift T.Z.susp (κ × κ₂)) (T.step.rep a))).symm
    change star (fullRep T a * lift T.Z.susp (κ × κ₂) (T.stepMult r)) = _
    rw [star_mul, h₁, h₂]
  have h : fullRep T a * (lifted T F F₂ m * fullOp T F F₂ M +
        fullOp T F F₂ M * lifted T F F₂ m) * fullRep T (star a) =
      Y * star Y := by
    have hl : lift T.Z.susp (κ × κ₂) (T.stepMult r) * lift T.Z.susp (κ × κ₂) (T.stepMult r) =
        (2 : ℝ) • lift T.Z.susp (κ × κ₂) (T.stepMult (q * q)) := by
      rw [← map_mul, ← map_mul]
      erw [hr]
      rw [map_smul, map_smul]
    rw [anticommutator T F F₂ m M q hq, hstar, ← hl]
    change _ = fullRep T a * lift T.Z.susp (κ × κ₂) (T.stepMult r) *
      (lift T.Z.susp (κ × κ₂) (T.stepMult r) * fullRep T (star a))
    simp only [mul_assoc]
  have hv : (fullRep T a).val *
        ((lifted T F F₂ m).val * (fullOp T F F₂ M).val +
          (fullOp T F F₂ M).val * (lifted T F F₂ m).val) *
        (fullRep (κ := κ) (κ₂ := κ₂) T (star a)).val = (Y * star Y).val := congrArg Subtype.val h
  rw [add_zero, hv]
  intro x
  obtain ⟨d, hd⟩ := (thilb T.Z.susp (κ × κ₂)).inner_positive ((star Y).val x)
  refine ⟨d, ?_⟩
  rw [← hd]
  exact (((thilb T.Z.susp (κ × κ₂)).isAdjoint_star Y).symm x ((star Y).val x)).symm

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

include hin hout hq in
theorem cls_product : cls c₁ ≫ cls c₂ = cls c₃ := by
  refine comp_eq_of_isKasparovProduct c₁ c₂ c₃ ⟨star_operator T F m,
    star_operator (base T.Z).step F₂ w, star_operator T.step (F.product F₂) M, Tmap T,
    ?_, dense_Tmap T, ?_, ?_, ?_, ?_, lifted T F F₂ m, ?_, ?_⟩
  · intro x x' y y'
    apply Tmap_inner
  · intro a x y
    apply Tmap_rep
  · intro x y
    apply Tmap_grading
  · intro g x y
    apply Tmap_act
  · intro x
    apply Tmap_connection (hin := hin) (hout := hout)
  · intro x y
    apply lifted_Tmap
  · intro a
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    apply positive (hq := hq)

end Product

end Bost.KK.CliffordTower
