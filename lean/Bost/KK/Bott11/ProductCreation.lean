module

public import Bost.KK.Bott11.BottCycle
public import Bost.KK.Bott11.ProductAmp
public import Bost.KK.Bott11.ProductMultiplier
public import Bost.KK.Bott11.ProductDense
public import Bost.Criterion.Universal.HilbertTensorCorner

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace Set
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := ℝ) (B := B₀)
local notation "H" => Plane.HS ℝ
local notation "K" => Osc.HZ
local notation "N" => HilbertTensor.hilb M H
local notation "P" => HilbertTensor.hilb M K
local notation "E" => bottHilbert X

local instance productCreationFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance productCreationPlaneFact : Fact (IsCStar ℝ (planeObj X).alg.carrier) :=
  ⟨(planeObj X).admissible.2.1⟩

local instance productCreationStarN : StarRing (N).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable N

local instance productCreationStarP : StarRing (P).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable P

local instance productCreationStarE : StarRing (bottHilbert X).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (bottHilbert X)

local instance productCreationStarPlane : StarRing (planeModule X).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (planeModule X)

def planeBasis (i : Fin 2) : Plane2 := EuclideanSpace.basisFun (Fin 2) ℝ i

theorem norm_planeBasis (i : Fin 2) : ‖planeBasis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i

def bottCoord (i : Fin 2) : (E).V →L[ℝ] (planeModule X).V :=
  HilbertTensor.annihilate (selfEquivariantModule (planeObj X).alg.action)
    (BottScalarCycle.spinorSpace (G := G) Plane2 baseVector norm_baseVector)
    (planeBasis i) (norm_planeBasis i)

theorem bott_ext {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F F' : (E).V →L[ℝ] Y}
    (h : ∀ (w : Plane2) (f : (planeModule X).V), F (tm X w f) = F' (tm X w f)) : F = F' :=
  ContinuousLinearMap.ext_on (HilbertTensor.dense_span_tmul (planeModule X) Plane2)
    (by rintro _ ⟨⟨w, f⟩, rfl⟩; exact h w f)

theorem bottCoord_tm (i : Fin 2) (w : Plane2) (f : (planeModule X).V) :
    bottCoord X i (tm X w f) = w i • f := by
  change HilbertTensor.annihilate (selfEquivariantModule (planeObj X).alg.action)
    (BottScalarCycle.spinorSpace (G := G) Plane2 baseVector norm_baseVector)
    (planeBasis i) (norm_planeBasis i)
    (HilbertTensor.tmul (planeModule X) Plane2 w f) = _
  erw [HilbertTensor.annihilate_tmul]
  rw [planeBasis, EuclideanSpace.basisFun_inner]

theorem sum_tm_bottCoord (x : (E).V) : ∑ i : Fin 2, tm X (planeBasis i) (bottCoord X i x) = x := by
  have he : ∑ i : Fin 2, (HilbertTensor.tmul (planeModule X) Plane2 (planeBasis i)).comp
      (bottCoord X i) = ContinuousLinearMap.id ℝ (E).V := by
    apply bott_ext X
    intro w f
    rw [sum_apply, id_apply]
    have h (i : Fin 2) : (HilbertTensor.tmul (planeModule X) Plane2 (planeBasis i)).comp
        (bottCoord X i) (tm X w f) =
        (HilbertTensor.tmul (planeModule X) Plane2).flip f (w i • planeBasis i) := by
      rw [comp_apply, bottCoord_tm, map_smul, map_smul]
      rfl
    simp_rw [h]
    rw [← map_sum]
    have hw : ∑ i : Fin 2, w i • planeBasis i = w := by
      simpa only [planeBasis, EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr w
    rw [hw]
    rfl
  have h := DFunLike.congr_fun he x
  rw [sum_apply] at h
  exact h

theorem bott_inner_coord (x y : (E).V) :
    (E).inner x y = ∑ i : Fin 2, star (bottCoord X i x) * bottCoord X i y := by
  have h (i : Fin 2) : (E).inner y (tm X (planeBasis i) (bottCoord X i x)) =
      star (star (bottCoord X i x) * bottCoord X i y) := by
    rw [← (E).inner_star]
    congr 1
    exact HilbertTensor.create_adjoint (selfEquivariantModule (planeObj X).alg.action)
      (BottScalarCycle.spinorSpace (G := G) Plane2 baseVector norm_baseVector)
      (planeBasis i) (norm_planeBasis i) (bottCoord X i x) y
  calc
    _ = (E).inner (∑ i : Fin 2, tm X (planeBasis i) (bottCoord X i x)) y := by
      rw [sum_tm_bottCoord]
    _ = star ((E).innerCLM y (∑ i : Fin 2, tm X (planeBasis i) (bottCoord X i x))) :=
      ((E).inner_star y _).symm
    _ = _ := by
      rw [map_sum, star_sum]
      apply Finset.sum_congr rfl
      intro i _
      change star ((E).inner y (tm X (planeBasis i) (bottCoord X i x))) = _
      rw [h, star_star]

theorem bottCoord_lift (T : (planeModule X).adjointable) (i : Fin 2) (x : (E).V) :
    bottCoord X i ((lift X T).val x) = T.val (bottCoord X i x) := by
  have h : (bottCoord X i).comp (lift X T).val = (T.val).comp (bottCoord X i) := by
    apply bott_ext X
    intro w f
    change bottCoord X i ((lift X T).val (tm X w f)) = T.val (bottCoord X i (tm X w f))
    rw [lift_tm, bottCoord_tm, bottCoord_tm, map_smul]
  exact DFunLike.congr_fun h x

theorem bottCoord_amp (m : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (x : (E).V) :
    bottCoord X i ((amp X m).val x) = ∑ j : Fin 2, m i j • bottCoord X j x := by
  have h : (bottCoord X i).comp (amp X m).val = ∑ j : Fin 2, m i j • bottCoord X j := by
    apply bott_ext X
    intro w f
    change bottCoord X i ((amp X m).val (tm X w f)) =
      (∑ j : Fin 2, m i j • bottCoord X j) (tm X w f)
    rw [amp_tm, bottCoord_tm, sum_apply]
    have hw : matrixOp m w i = ∑ j : Fin 2, m i j * w j := by
      change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) m w).ofLp i = _
      rw [Matrix.ofLp_toEuclideanCLM]
      rfl
    rw [hw, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_apply, bottCoord_tm, smul_smul]
  have he := DFunLike.congr_fun h x
  rw [comp_apply, sum_apply] at he
  exact he

def piPlane : (planeModule X).V →L[ℝ] ((N).V →L[ℝ] (N).V) := piCLM X

def creation : (E).V →L[ℝ] ((N).V →L[ℝ] (P).V) :=
  ∑ i : Fin 2, ((compL ℝ (N).V (N).V (P).V) (productAmpInj X i)).comp
    ((piPlane X).comp (bottCoord X i))

theorem creation_apply (e : (E).V) (z : (N).V) :
    creation X e z = ∑ i : Fin 2, productAmpInj X i (diracValue X (bottCoord X i e) z) := by
  rw [creation, sum_apply, sum_apply]
  rfl

theorem creation_inner (e e' : (E).V) (x y : (N).V) :
    (P).inner (creation X e x) (creation X e' y) =
      (N).inner x (diracValue X ((E).inner e e') y) := by
  rw [creation_apply, creation_apply, bott_inner_coord]
  have hsum : diracValue X (∑ i : Fin 2, star (bottCoord X i e) * bottCoord X i e') y =
      ∑ i : Fin 2, diracValue X (star (bottCoord X i e) * bottCoord X i e') y := by
    change piCLM X (∑ i : Fin 2, star (bottCoord X i e) * bottCoord X i e') y = _
    rw [map_sum, sum_apply]
    rfl
  change _ = (N).innerCLM x (diracValue X (∑ i : Fin 2, star (bottCoord X i e) * bottCoord X i e') y)
  rw [hsum, map_sum]
  let a := fun i : Fin 2 => productAmpInj X i (diracValue X (bottCoord X i e) x)
  let b := fun i : Fin 2 => productAmpInj X i (diracValue X (bottCoord X i e') y)
  change (P).inner (∑ i, a i) (∑ j, b j) = _
  calc
    _ = ∑ i : Fin 2, ∑ j : Fin 2, (P).inner (a i) (b j) := by
      rw [← (P).inner_star]
      change star ((P).innerCLM (∑ j, b j) (∑ i, a i)) = _
      rw [map_sum, star_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show (P).innerCLM (∑ j, b j) (a i) = (P).inner (∑ j, b j) (a i) from rfl, (P).inner_star]
      change (P).innerCLM (a i) (∑ j, b j) = _
      rw [map_sum]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [a, b, productAmpInj_orthogonal]
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl, diracValue_mul]
        exact isAdjoint_diracValue X (bottCoord X i e) x
          (diracValue X (bottCoord X i e') y)
      · intro j _ hj
        rw [ite_eq_right (Ne.symm hj)]
      · intro h
        exact absurd (Finset.mem_univ i) h

theorem creation_dense :
    Dense (Submodule.span ℝ (range fun p : (E).V × (N).V => creation X p.1 p.2) : Set (P).V) := by
  let S := (Submodule.span ℝ (range fun p : (E).V × (N).V => creation X p.1 p.2)).topologicalClosure
  have hJ (i : Fin 2) (z : (N).V) : productAmpInj X i z ∈ S := by
    have hspan : Submodule.span ℝ (range fun p : sub X × (N).V => diracValue X p.1 p.2) ≤
        S.comap (productAmpInj X i).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨f, y⟩, rfl⟩
      have h : creation X (tm X (planeBasis i) f) y = productAmpInj X i (diracValue X f y) := by
        rw [creation_apply]
        have hc (j : Fin 2) : bottCoord X j (tm X (planeBasis i) f) = if j = i then f else 0 := by
          rw [bottCoord_tm]
          have hb : planeBasis i j = if j = i then 1 else 0 := by
            rw [planeBasis, EuclideanSpace.basisFun_apply, PiLp.single_apply]
          rw [hb]
          split
          · rw [one_smul]
          · rw [zero_smul]
        rw [Finset.sum_eq_single i]
        · rw [hc, ite_eq_left rfl]
        · intro j _ hj
          rw [hc, ite_eq_right hj]
          have h0 : diracValue X (0 : sub X) = 0 := by
            change piCLM X 0 = 0
            exact map_zero _
          rw [h0, zero_apply, map_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      change productAmpInj X i (diracValue X f y) ∈ S
      rw [← h]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(_, _), rfl⟩)
    exact closure_minimal (fun y hy => hspan hy)
      ((Submodule.isClosed_topologicalClosure _).preimage (productAmpInj X i).continuous)
      (diracValue_dense X z)
  have hP (z : (P).V) : z ∈ S := by
    rw [← sum_productAmpInj_proj X z]
    exact Submodule.sum_mem _ fun i _ => hJ i _
  exact dense_closure.mp (fun z => subset_closure (hP z))

theorem productRep_tmul (a : B₀) (v : K) (n : B₀) :
    BottScalarCycle.representation X K a (HilbertTensor.tmul M K v n) =
      HilbertTensor.tmul M K v (a * n) :=
  BottScalarCycle.repBase_tmul X K a n v

theorem creation_rep (a : B₀) (e : (E).V) (z : (N).V) :
    BottScalarCycle.representation X K a (creation X e z) =
      creation X ((lift X (aOp X a)).val e) z := by
  rw [creation_apply, creation_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc : bottCoord X i ((lift X (aOp X a)).val e) = constElement X a (bottCoord X i e) :=
    bottCoord_lift X (aOp X a) i e
  have h : (BottScalarCycle.representation X K a).comp (productAmpInj X i) =
      (productAmpInj X i).comp (leftCoeff X a) := by
    apply mixedAmp_ext H K B₀ M
    intro d n
    rw [comp_apply, comp_apply, leftCoeff_tmul, productAmpInj, mixedAmp_tmul, mixedAmp_tmul,
      productRep_tmul]
  rw [hc, diracValue_constElement, comp_apply]
  exact DFunLike.congr_fun h (diracValue X (bottCoord X i e) z)

theorem creation_grade (e : (E).V) (z : (N).V) :
    (matrixAmp X K Osc.grading).val (creation X e z) =
      creation X ((amp X gradingMatrix).val e) ((amp2 X (Plane.gamma ℝ)).val z) := by
  rw [creation_apply, creation_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc : bottCoord X i ((amp X gradingMatrix).val e) =
      (if i = 0 then (1 : ℝ) else -1) • bottCoord X i e := by
    rw [bottCoord_amp, Fin.sum_univ_two]
    fin_cases i <;> simp [gradingMatrix]
  have h : (matrixAmp X K Osc.grading).val.comp (productAmpInj X i) =
      (if i = 0 then (1 : ℝ) else -1) • (productAmpInj X i).comp (amp2 X (Plane.gamma ℝ)).val := by
    apply mixedAmp_ext H K B₀ M
    intro d n
    change (matrixAmp X K Osc.grading).val (productAmpInj X i (HilbertTensor.tmul M H d n)) =
      (if i = 0 then (1 : ℝ) else -1) •
        productAmpInj X i ((amp2 X (Plane.gamma ℝ)).val (HilbertTensor.tmul M H d n))
    rw [productAmpInj, mixedAmp_tmul, matrixAmp_tmul, amp2_tmul, mixedAmp_tmul, grading_productInj,
      map_smul, smul_apply]
  have hs : diracValue X ((if i = 0 then (1 : ℝ) else -1) • bottCoord X i e) =
      (if i = 0 then (1 : ℝ) else -1) • diracValue X (bottCoord X i e) := by
    change piCLM X (_ • _) = _ • piCLM X _
    exact map_smul _ _ _
  have hg := DFunLike.congr_fun (grading_commutes_diracValue X (bottCoord X i e)) z
  change (amp2 X (Plane.gamma ℝ)).val (diracValue X (bottCoord X i e) z) =
    diracValue X (bottCoord X i e) ((amp2 X (Plane.gamma ℝ)).val z) at hg
  have hh := DFunLike.congr_fun h (diracValue X (bottCoord X i e) z)
  change (matrixAmp X K Osc.grading).val (productAmpInj X i (diracValue X (bottCoord X i e) z)) =
    (if i = 0 then (1 : ℝ) else -1) •
      productAmpInj X i ((amp2 X (Plane.gamma ℝ)).val (diracValue X (bottCoord X i e) z)) at hh
  rw [hh, hg, hc, hs, smul_apply, map_smul]

theorem bottCoord_act (g : G) (i : Fin 2) (x : (E).V) :
    bottCoord X i ((bottModule X).act g x) = (planeObj X).alg.action g (bottCoord X i x) := by
  let actMap := ((bottModule X).act g).toLinearIsometry.toContinuousLinearMap
  let actSub : (planeModule X).V →L[ℝ] (planeModule X).V :=
    ((selfEquivariantModule (planeObj X).alg.action).act g).toLinearIsometry.toContinuousLinearMap
  have h : (bottCoord X i).comp actMap = actSub.comp (bottCoord X i) := by
    apply bott_ext X
    intro w f
    change bottCoord X i ((bottModule X).act g (tm X w f)) = actSub (bottCoord X i (tm X w f))
    have ht : (bottModule X).act g (tm X w f) = tm X w (actSub f) :=
      BottScalarCycle.tensor_act_tmul (planeObj X) Plane2 baseVector norm_baseVector g w f
    rw [ht, bottCoord_tm, bottCoord_tm, map_smul]
  exact DFunLike.congr_fun h x

theorem creation_act [SeparableSpace K] (v₀ : K) (hv : ‖v₀‖ = 1) (g : G) (e : (E).V) (z : (N).V) :
    (BottScalarCycle.tensorModule X K v₀ hv).act g (creation X e z) =
      creation X ((bottModule X).act g e) ((diracModule X).act g z) := by
  rw [creation_apply, creation_apply]
  change ((BottScalarCycle.tensorModule X K v₀ hv).act g).toLinearIsometry.toContinuousLinearMap
    (∑ i : Fin 2, productAmpInj X i (diracValue X (bottCoord X i e) z)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : ((BottScalarCycle.tensorModule X K v₀ hv).act g).toLinearIsometry.toContinuousLinearMap.comp
      (productAmpInj X i) = (productAmpInj X i).comp
        ((diracModule X).act g).toLinearIsometry.toContinuousLinearMap := by
    apply mixedAmp_ext H K B₀ M
    intro d n
    change (BottScalarCycle.tensorModule X K v₀ hv).act g
        (productAmpInj X i (HilbertTensor.tmul M H d n)) =
      productAmpInj X i ((diracModule X).act g (HilbertTensor.tmul M H d n))
    rw [productAmpInj, mixedAmp_tmul, BottScalarCycle.tensor_act_tmul,
      BottScalarCycle.tensor_act_tmul, mixedAmp_tmul]
  have hh := DFunLike.congr_fun h (diracValue X (bottCoord X i e) z)
  change (BottScalarCycle.tensorModule X K v₀ hv).act g
      (productAmpInj X i (diracValue X (bottCoord X i e) z)) =
    productAmpInj X i ((diracModule X).act g (diracValue X (bottCoord X i e) z)) at hh
  refine hh.trans ?_
  rw [diracValue_act, bottCoord_act]
  rfl

theorem lift_all (e : (E).V) (z : (N).V) :
    (matrixAmp X K Osc.clifford).val (creation X e z) =
      creation X ((bottOperator X).val e) z := by
  have hcoord (i : Fin 2) : bottCoord X i ((bottOperator X).val e) =
      upperMatrix i 0 • (wOp X).val (bottCoord X 0 e) +
          upperMatrix i 1 • (wOp X).val (bottCoord X 1 e) +
        (lowerMatrix i 0 • (wBarOp X).val (bottCoord X 0 e) +
          lowerMatrix i 1 • (wBarOp X).val (bottCoord X 1 e)) := by
    have hop : (bottOperator X).val e = (amp X upperMatrix).val ((lift X (wOp X)).val e) +
        (amp X lowerMatrix).val ((lift X (wBarOp X)).val e) := by rfl
    rw [hop, map_add, bottCoord_amp, bottCoord_amp, Fin.sum_univ_two, Fin.sum_univ_two,
      bottCoord_lift, bottCoord_lift, bottCoord_lift, bottCoord_lift]
  have h0 : bottCoord X 0 ((bottOperator X).val e) =
      mulElement X bottFunction (bottCoord X 1 e) := by
    rw [hcoord]
    change (0 : ℝ) • (wOp X).val (bottCoord X 0 e) + (1 : ℝ) • (wOp X).val (bottCoord X 1 e) +
      ((0 : ℝ) • (wBarOp X).val (bottCoord X 0 e) + (0 : ℝ) • (wBarOp X).val (bottCoord X 1 e)) = _
    rw [zero_smul, one_smul, zero_add, zero_smul, zero_smul, add_zero, add_zero]
    rfl
  have h1 : bottCoord X 1 ((bottOperator X).val e) =
      mulElement X bottFunction.conjugate (bottCoord X 0 e) := by
    rw [hcoord]
    change (0 : ℝ) • (wOp X).val (bottCoord X 0 e) + (0 : ℝ) • (wOp X).val (bottCoord X 1 e) +
      ((1 : ℝ) • (wBarOp X).val (bottCoord X 0 e) + (0 : ℝ) • (wBarOp X).val (bottCoord X 1 e)) = _
    rw [zero_smul, zero_smul, add_zero, zero_add, one_smul, zero_smul, add_zero]
    rfl
  have hA (i j : Fin 2) (T : Plane.SOp ℝ)
      (hT : ∀ d : H, Osc.clifford (productInj i d) = productInj j (T d)) (y : (N).V) :
      (matrixAmp X K Osc.clifford).val (productAmpInj X i y) =
        productAmpInj X j ((amp2 X T).val y) := by
    have h : (matrixAmp X K Osc.clifford).val.comp (productAmpInj X i) =
        (productAmpInj X j).comp (amp2 X T).val := by
      apply mixedAmp_ext H K B₀ M
      intro d n
      change (matrixAmp X K Osc.clifford).val (productAmpInj X i (HilbertTensor.tmul M H d n)) =
        productAmpInj X j ((amp2 X T).val (HilbertTensor.tmul M H d n))
      rw [productAmpInj, productAmpInj, mixedAmp_tmul, matrixAmp_tmul, amp2_tmul, mixedAmp_tmul, hT]
    exact DFunLike.congr_fun h y
  have hp : (amp2 X (Plane.rep ℝ Osc.reMul + Plane.rep ℝ Osc.imMul * Plane.reflection ℝ)).val =
      (amp2 X (Plane.rep ℝ Osc.reMul)).val + (amp2 X (Plane.rep ℝ Osc.imMul)).val * flipOp X := by
    unfold flipOp
    exact congrArg Subtype.val ((map_add (scalarAmpCLM' H B₀ M) _ _).trans
      (congrArg _ (map_mul (scalarAmpCLM' H B₀ M) _ _)))
  have hm : (amp2 X (Plane.rep ℝ Osc.reMul - Plane.rep ℝ Osc.imMul * Plane.reflection ℝ)).val =
      (amp2 X (Plane.rep ℝ Osc.reMul)).val - (amp2 X (Plane.rep ℝ Osc.imMul)).val * flipOp X := by
    unfold flipOp
    exact congrArg Subtype.val ((map_sub (scalarAmpCLM' H B₀ M) _ _).trans
      (congrArg _ (map_mul (scalarAmpCLM' H B₀ M) _ _)))
  rw [creation_apply, creation_apply, Fin.sum_univ_two, Fin.sum_univ_two, map_add,
    hA 0 1 _ clifford_productInj_zero, hA 1 0 _ clifford_productInj_one, h0, h1, diracValue_bott,
    diracValue_bott_conjugate, hp, hm, add_comm]
  rfl

end Bost.KK.Bott11
