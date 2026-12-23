module

public import Bost.KK.CliffordTower.Pairing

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

def block (v : Coord κ) (A : Coord κ₂ →L[ℝ] Coord κ₂) (h : T.Z.susp.alg.carrier) : (thilb T.Z.susp κ₂).V →L[ℝ] (thilb T.Z.susp (κ × κ₂)).V :=
  ∑ j, (HilbertTensor.tmul (Self T.Z.susp) (Coord (κ × κ₂))
      (cross v (A (EuclideanSpace.single j 1)))).comp
    ((ContinuousLinearMap.mul ℝ T.Z.susp.alg.carrier h).comp (ann T.Z.susp j))

omit [DecidableEq κ] [Nonempty κ] in
theorem block_tm (v : Coord κ) (A : Coord κ₂ →L[ℝ] Coord κ₂) (h : T.Z.susp.alg.carrier)
    (u : Coord κ₂) (f : T.Z.susp.alg.carrier) :
    block T v A h (tm T.Z.susp κ₂ u f) =
      tm T.Z.susp (κ × κ₂) (cross v (A u)) (h * (show T.Z.susp.alg.carrier from f)) := by
  have hc : cross v (A u) = ∑ j, u j • cross v (A (EuclideanSpace.single j 1)) := by
    conv_lhs => rw [← sum_single u]
    rw [map_sum]
    ext p
    simp only [cross_apply, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [block, _root_.sum_apply, hc, tm_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change HilbertTensor.tmul (Self T.Z.susp) (Coord (κ × κ₂)) _
    (h * ann T.Z.susp j (tm T.Z.susp κ₂ u f)) = _
  rw [ann_tm, mul_smul_comm]
  exact map_smul (HilbertTensor.tmul (Self T.Z.susp) (Coord (κ × κ₂))
    (cross v (A (EuclideanSpace.single j 1)))) _ _

omit [DecidableEq κ] [Nonempty κ] in
theorem block_compact (v : Coord κ) (A : Coord κ₂ →L[ℝ] Coord κ₂) (h : T.Z.susp.alg.carrier) :
    block T v A h ∈ (thilb T.Z.susp κ₂).mixedCompactOperators (thilb T.Z.susp (κ × κ₂)) := by
  refine Submodule.sum_mem _ fun j _ => ?_
  let u := cross v (A (EuclideanSpace.single j 1))
  let L : T.Z.susp.alg.carrier →L[ℝ] ((thilb T.Z.susp κ₂).V →L[ℝ] (thilb T.Z.susp (κ × κ₂)).V) :=
    (ContinuousLinearMap.compL ℝ (thilb T.Z.susp κ₂).V T.Z.susp.alg.carrier (thilb T.Z.susp (κ × κ₂)).V
        (HilbertTensor.tmul (Self T.Z.susp) (Coord (κ × κ₂)) u)).comp
      ((ContinuousLinearMap.compL ℝ (thilb T.Z.susp κ₂).V T.Z.susp.alg.carrier T.Z.susp.alg.carrier).flip (ann T.Z.susp j) ∘L
        ContinuousLinearMap.mul ℝ T.Z.susp.alg.carrier)
  let K := (thilb T.Z.susp κ₂).mixedCompactOperators (thilb T.Z.susp (κ × κ₂))
  have hle : Submodule.span ℝ (range fun p : T.Z.susp.alg.carrier × T.Z.susp.alg.carrier => p.1 * star p.2) ≤
      K.comap L.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨k, l⟩, rfl⟩
    have he : L (k * star l) = (thilb T.Z.susp κ₂).mixedRankOne (thilb T.Z.susp (κ × κ₂))
        (tm T.Z.susp (κ × κ₂) u k) (tm T.Z.susp κ₂ (EuclideanSpace.single j 1) l) := by
      refine ContinuousLinearMap.ext fun y => ?_
      rw [HilbertModule.mixedRankOne_apply, inner_tm_ann]
      change tm T.Z.susp (κ × κ₂) u (k * star l * ann T.Z.susp j y) =
        (thilb T.Z.susp (κ × κ₂)).right (star l * ann T.Z.susp j y) (tm T.Z.susp (κ × κ₂) u k)
      rw [mul_assoc]
      exact (HilbertTensor.right_tmul_eq (Self T.Z.susp) (Coord (κ × κ₂)) _ u k).symm
    change L (k * star l) ∈ K
    rw [he]
    exact (thilb T.Z.susp κ₂).mixedRankOne_mem_compact _ _ _
  have hcl : IsClosed (L ⁻¹' (K : Set ((thilb T.Z.susp κ₂).V →L[ℝ] (thilb T.Z.susp (κ × κ₂)).V))) :=
    (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  change L h ∈ K
  exact closure_minimal (fun a ha => hle ha) hcl
    (RealCStar.mem_closure_span_mul_star_rclike T.Z.susp.admissible.2.1 h)

include hin hout in
theorem Tmap_connection (x : (thilb T.Z κ).V) :
    (Tmap T x).comp (outerOp T F₂ w) -
        (fullOp T F F₂ M).val.comp (Tmap T ((amp T.Z κ F.grading).val x)) ∈
      (thilb T.Z.susp κ₂).mixedCompactOperators (thilb T.Z.susp (κ × κ₂)) := by
  let K := (thilb T.Z.susp κ₂).mixedCompactOperators (thilb T.Z.susp (κ × κ₂))
  let A₂ : (thilb T.Z.susp κ₂).V →L[ℝ] (thilb T.Z.susp κ₂).V := outerOp T F₂ w
  let A₃ : (thilb T.Z.susp (κ × κ₂)).V →L[ℝ] (thilb T.Z.susp (κ × κ₂)).V :=
    (fullOp T F F₂ M).val
  let A₁ : (thilb T.Z κ).V →L[ℝ] (thilb T.Z κ).V := (amp T.Z κ F.grading).val
  let D : (thilb T.Z κ).V →L[ℝ]
      ((thilb T.Z.susp κ₂).V →L[ℝ] (thilb T.Z.susp (κ × κ₂)).V) :=
    (ContinuousLinearMap.compL ℝ (thilb T.Z.susp κ₂).V (thilb T.Z.susp κ₂).V
        (thilb T.Z.susp (κ × κ₂)).V).flip A₂ ∘L Tmap T -
      ContinuousLinearMap.compL ℝ (thilb T.Z.susp κ₂).V (thilb T.Z.susp (κ × κ₂)).V
          (thilb T.Z.susp (κ × κ₂)).V A₃ ∘L Tmap T ∘L A₁
  change D x ∈ K
  have hD (v : Coord κ) (z : B) : D (tm T.Z κ v z) ∈ K := by
    have he : D (tm T.Z κ v z) =
        block T v (matrixOp κ₂ (F₂.gen 0)) (decayElement T _ hout z) -
          ∑ i, block T (matrixOp κ (F.gen i) (matrixOp κ F.grading v)) 1
            (decayElement T _ (hin i) z) := by
      refine ext_dense fun u f => ?_
      have h₂ : outerOp T F₂ w (tm T.Z.susp κ₂ u f) = tm T.Z.susp κ₂ (matrixOp κ₂ (F₂.gen 0) u)
          (outerAct T (w 0) f) := by
        refine (operator_tm (base T.Z).step F₂ w u f).trans ?_
        rw [Fin.sum_univ_one]
        rfl
      have h₁ : (amp T.Z κ F.grading).val (tm T.Z κ v z) =
          tm T.Z κ (matrixOp κ F.grading v) z :=
        amp_tm F.grading v z
      have h₃ : (fullOp T F F₂ M).val (tm T.Z.susp (κ × κ₂) (cross (matrixOp κ F.grading v) u)
            (inc T z f)) =
          (∑ i : Fin n, tm T.Z.susp (κ × κ₂) (cross (matrixOp κ (F.gen i) (matrixOp κ F.grading v)) u)
              (stepAct T (M i.castSucc) (inc T z f))) +
            tm T.Z.susp (κ × κ₂) (cross v (matrixOp κ₂ (F₂.gen 0) u))
              (stepAct T (M (Fin.last n)) (inc T z f)) := by
        refine (operator_tm T.step (F.product F₂) M (cross (matrixOp κ F.grading v) u)
          (inc T z f)).trans ?_
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hg : (F.product F₂).gen i.castSucc = F.gen i ⊗ₖ 1 := by simp [Frame.product]
          rw [hg, matrixOp_cross, map_one]
          rfl
        · have hg : (F.product F₂).gen (Fin.last n) = F.grading ⊗ₖ F₂.gen 0 := by
            simp [Frame.product]
          have hv : matrixOp κ F.grading (matrixOp κ F.grading v) = v := by
            rw [← mul_apply_eq_comp, ← map_mul, F.grading_square, map_one]
            rfl
          rw [hg, matrixOp_cross, hv]
          rfl
      have h₄ : inc T z (outerAct T (w 0) f) = stepAct T (outer T w) (inc T z f) :=
        ZeroAtInftyContinuousMap.ext (α := openCube 1) (β := B) fun t => by
          have hc (s : ℝ) : slice (outer T w) s =
              algebraMap ℝ (T.E →ᵇ ℝ) (w 0 (PUnit.unit, s)) := rfl
          change z * (w 0 (PUnit.unit, line t) • values T f t) =
            (T.mult (slice (outer T w) (line t))).val (z * values T f t)
          rw [hc, AlgHom.commutes, mul_smul_comm]
          rfl
      have h₅ : stepAct T (outer T w) (inc T z f) - stepAct T (M (Fin.last n)) (inc T z f) =
          decayElement T _ hout z * f := by
        rw [← stepAct_inc T _ hout]
        refine ZeroAtInftyContinuousMap.ext (α := openCube 1) (β := B) fun t => ?_
        change (T.mult (slice (outer T w) (line t))).val (z * values T f t) -
            (T.mult (slice (M (Fin.last n)) (line t))).val (z * values T f t) =
          (T.mult (slice (outer T w) (line t) - slice (M (Fin.last n)) (line t))).val
            (z * values T f t)
        rw [map_sub]
        rfl
      change Tmap T (tm T.Z κ v z) (outerOp T F₂ w (tm T.Z.susp κ₂ u f)) -
          (fullOp T F F₂ M).val
            (Tmap T ((amp T.Z κ F.grading).val (tm T.Z κ v z)) (tm T.Z.susp κ₂ u f)) =
        block T v (matrixOp κ₂ (F₂.gen 0)) (decayElement T _ hout z) (tm T.Z.susp κ₂ u f) -
          (∑ i, block T (matrixOp κ (F.gen i) (matrixOp κ F.grading v)) 1
            (decayElement T _ (hin i) z)) (tm T.Z.susp κ₂ u f)
      rw [h₁, h₂, Tmap_tm, Tmap_tm, h₃, h₄, block_tm, _root_.sum_apply, ← h₅]
      have hb (i : Fin n) : block T (matrixOp κ (F.gen i) (matrixOp κ F.grading v)) 1
            (decayElement T _ (hin i) z) (tm T.Z.susp κ₂ u f) =
          tm T.Z.susp (κ × κ₂) (cross (matrixOp κ (F.gen i) (matrixOp κ F.grading v)) u)
            (stepAct T (M i.castSucc) (inc T z f)) := by
        rw [block_tm, stepAct_inc T _ (hin i)]
        rfl
      simp only [hb]
      have hs : tm T.Z.susp (κ × κ₂) (cross v (matrixOp κ₂ (F₂.gen 0) u))
            (stepAct T (outer T w) (inc T z f) - stepAct T (M (Fin.last n)) (inc T z f)) =
          tm T.Z.susp (κ × κ₂) (cross v (matrixOp κ₂ (F₂.gen 0) u))
              (stepAct T (outer T w) (inc T z f)) -
            tm T.Z.susp (κ × κ₂) (cross v (matrixOp κ₂ (F₂.gen 0) u))
              (stepAct T (M (Fin.last n)) (inc T z f)) :=
        map_sub (HilbertTensor.tmul (Self T.Z.susp) (Coord (κ × κ₂))
          (cross v (matrixOp κ₂ (F₂.gen 0) u))) _ _
      rw [hs]
      abel
    rw [he]
    exact K.sub_mem (block_compact T _ _ _) (K.sum_mem fun i _ => block_compact T _ _ _)
  have hle : Submodule.span ℝ (range fun p : Coord κ × B => tm T.Z κ p.1 p.2) ≤
      K.comap D.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨v, z⟩, rfl⟩
    exact hD v z
  have hcl : IsClosed (D ⁻¹' (K : Set ((thilb T.Z.susp κ₂).V →L[ℝ] (thilb T.Z.susp (κ × κ₂)).V))) :=
    (Submodule.isClosed_topologicalClosure _).preimage D.continuous
  exact closure_minimal (fun a ha => hle ha) hcl (dense_tm x)

end Product

end Bost.KK.CliffordTower
