module

public import Bost.KK.Bott11.BottElement

@[expose] public noncomputable section

open CategoryTheory Matrix

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal
open Factorization.Kernel

universe u v

set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

def baseVector : Plane2 := EuclideanSpace.single 0 1

theorem norm_baseVector : ‖baseVector‖ = 1 := by simp [baseVector]

def matrixOp : Matrix (Fin 2) (Fin 2) ℝ →⋆ₐ[ℝ] (Plane2 →L[ℝ] Plane2) :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).toStarAlgHom

def gradingMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

def upperMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

def lowerMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

theorem star_gradingMatrix : star gradingMatrix = gradingMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gradingMatrix]

theorem star_upperMatrix : star upperMatrix = lowerMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperMatrix, lowerMatrix]

theorem star_lowerMatrix : star lowerMatrix = upperMatrix := by
  rw [← star_upperMatrix, star_star]

theorem gradingMatrix_square : gradingMatrix * gradingMatrix = 1 := by
  simp [gradingMatrix, Matrix.one_fin_two]

theorem upperMatrix_square : upperMatrix * upperMatrix = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperMatrix]

theorem lowerMatrix_square : lowerMatrix * lowerMatrix = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerMatrix]

theorem upper_add_lower : upperMatrix * lowerMatrix + lowerMatrix * upperMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperMatrix, lowerMatrix]

theorem grading_upper : gradingMatrix * upperMatrix = -(upperMatrix * gradingMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gradingMatrix, upperMatrix]

theorem grading_lower : gradingMatrix * lowerMatrix = -(lowerMatrix * gradingMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gradingMatrix, lowerMatrix]

abbrev bottModule : EquivariantHilbertModule (planeObj X).alg.action :=
  BottScalarCycle.tensorModule (planeObj X) Plane2 baseVector norm_baseVector

abbrev bottHilbert : HilbertModule ℝ (planeObj X).alg.carrier :=
  HilbertTensor.hilb (𝕜 := ℝ) (planeModule X) Plane2

local instance : Fact (IsCStar ℝ (planeObj X).alg.carrier) := ⟨(planeObj X).admissible.2.1⟩

local instance : StarRing (bottHilbert X).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (bottHilbert X)

local instance : StarRing (planeModule X).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (planeModule X)

def amp : Matrix (Fin 2) (Fin 2) ℝ →⋆ₐ[ℝ] (bottHilbert X).adjointable :=
  (BottScalarCycle.ampHom (planeObj X) Plane2).comp matrixOp

def lift : (planeModule X).adjointable →⋆ₐ[ℝ] (bottHilbert X).adjointable :=
  coeffAmp Plane2 (planeObj X).alg.carrier (planeModule X)

abbrev tm (v : Plane2) (f : (planeModule X).V) : (bottHilbert X).V :=
  HilbertTensor.tmul (planeModule X) Plane2 v f

theorem amp_tm (m : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane2) (f : (planeModule X).V) :
    (amp X m).val (tm X v f) = tm X (matrixOp m v) f :=
  BottScalarCycle.matrixAmp_tmul (planeObj X) Plane2 (matrixOp m) v f

theorem lift_tm (T : (planeModule X).adjointable) (v : Plane2) (f : (planeModule X).V) :
    (lift X T).val (tm X v f) = tm X v (T.val f) :=
  coeffAmp_tmul Plane2 (planeObj X).alg.carrier (planeModule X) T v f

theorem amp_lift_comm (m : Matrix (Fin 2) (Fin 2) ℝ) (T : (planeModule X).adjointable) :
    amp X m * lift X T = lift X T * amp X m := by
  apply Subtype.ext
  apply HilbertTensor.ext_tmul (planeModule X) Plane2
  intro v f
  change (amp X m).val ((lift X T).val (tm X v f)) = (lift X T).val ((amp X m).val (tm X v f))
  rw [lift_tm, amp_tm, amp_tm, lift_tm]

def wOp : (planeModule X).adjointable := mulMultiplier X bottFunction

def wBarOp : (planeModule X).adjointable := mulMultiplier X bottFunction.conjugate

def aOp (a : X.alg.carrier) : (planeModule X).adjointable := constHom X a

theorem star_wOp : star (wOp X) = wBarOp X :=
  Subtype.ext (((planeModule X).isAdjoint_star (wOp X)).unique (mulCLM_isAdjoint X bottFunction))

theorem star_wBarOp : star (wBarOp X) = wOp X := by rw [← star_wOp, star_star]

theorem wOp_aOp (a : X.alg.carrier) : wOp X * aOp X a = aOp X a * wOp X := by
  refine Subtype.ext (ContinuousLinearMap.ext fun f => ?_)
  change mulElement X bottFunction (constElement X a f) =
    constElement X a (mulElement X bottFunction f)
  exact val_ext X fun t => (mul_smul_comm (bottFunction.toFun t) ((form X).ι a) (val X f t)).symm

theorem wBarOp_aOp (a : X.alg.carrier) : wBarOp X * aOp X a = aOp X a * wBarOp X := by
  refine Subtype.ext (ContinuousLinearMap.ext fun f => ?_)
  change mulElement X bottFunction.conjugate (constElement X a f) =
    constElement X a (mulElement X bottFunction.conjugate f)
  exact val_ext X fun t =>
    (mul_smul_comm (bottFunction.conjugate.toFun t) ((form X).ι a) (val X f t)).symm

theorem wBarOp_wOp_aOp (a : X.alg.carrier) :
    wBarOp X * (wOp X * aOp X a) - aOp X a =
      -fullLeftHom (planeObj X) (radialElement X a) :=
  Subtype.ext (ContinuousLinearMap.ext fun f => bott_square X a f)

theorem wOp_wBarOp_aOp (a : X.alg.carrier) :
    wOp X * (wBarOp X * aOp X a) - aOp X a =
      -fullLeftHom (planeObj X) (radialElement X a) :=
  Subtype.ext (ContinuousLinearMap.ext fun f => bott_square' X a f)

def radialOp (a : X.alg.carrier) : (planeModule X).adjointable :=
  fullLeftHom (planeObj X) (radialElement X a)

theorem square_identity {M S R : Type*} [Ring M] [Ring S] [Ring R] (α : M →+* R) (β : S →+* R)
    (hc : ∀ m s, α m * β s = β s * α m) (p q : M) (hp : p * p = 0) (hq : q * q = 0)
    (h1 : p * q + q * p = 1) (w v a r : S) (h₁ : v * (w * a) - a = -r) (h₂ : w * (v * a) - a = -r) :
    ((α p * β v + α q * β w) * (α p * β v + α q * β w) - 1) * β a = -β r := by
  have h (m n : M) (s t : S) : α m * β s * (α n * β t) = α (m * n) * β (s * t) := by
    rw [mul_assoc, ← mul_assoc (β s), ← hc, mul_assoc (α n), ← mul_assoc, ← map_mul, ← map_mul]
  have hsq : (α p * β v + α q * β w) * (α p * β v + α q * β w) =
      α (p * q) * β (v * w) + α (q * p) * β (w * v) := by
    rw [add_mul, mul_add, mul_add, h, h, h, h, hp, hq, map_zero, zero_mul, zero_mul, zero_add,
      add_zero]
  have hone : α (p * q) + α (q * p) = 1 := by rw [← map_add, h1, map_one]
  have e₁ : α (p * q) * β (v * w) * β a = α (p * q) * β a + α (p * q) * -β r := by
    rw [mul_assoc, ← map_mul, mul_assoc v, ← mul_add, ← map_neg, ← map_add, ← h₁,
      add_sub_cancel]
  have e₂ : α (q * p) * β (w * v) * β a = α (q * p) * β a + α (q * p) * -β r := by
    rw [mul_assoc, ← map_mul, mul_assoc w, ← mul_add, ← map_neg, ← map_add, ← h₂,
      add_sub_cancel]
  rw [sub_mul, one_mul, hsq, add_mul, e₁, e₂, add_add_add_comm, ← add_mul, ← add_mul, hone,
    one_mul, one_mul, add_sub_cancel_left]

def bottOperator : (bottHilbert X).adjointable :=
  amp X upperMatrix * lift X (wOp X) + amp X lowerMatrix * lift X (wBarOp X)

def bottRepresentation : X.alg.carrier →ₙₐ[ℝ] ((bottHilbert X).V →L[ℝ] (bottHilbert X).V) where
  toFun a := (lift X (aOp X a)).val
  map_smul' r a := by
    change (lift X (constHom X (r • a))).val = r • (lift X (constHom X a)).val
    rw [map_smul (constHom X), map_smul (lift X)]
    rfl
  map_zero' := by
    change (lift X (constHom X 0)).val = 0
    rw [map_zero (constHom X), map_zero (lift X)]
    rfl
  map_add' a b := by
    change (lift X (constHom X (a + b))).val =
      (lift X (constHom X a)).val + (lift X (constHom X b)).val
    rw [map_add (constHom X), map_add (lift X)]
    rfl
  map_mul' a b := by
    change (lift X (constHom X (a * b))).val =
      (lift X (constHom X a)).val * (lift X (constHom X b)).val
    rw [map_mul (constHom X), map_mul (lift X)]
    rfl

theorem star_bottOperator : star (bottOperator X) = bottOperator X := by
  have hu : star (amp X upperMatrix) = amp X lowerMatrix := by
    rw [← map_star, star_upperMatrix]
  have hl : star (amp X lowerMatrix) = amp X upperMatrix := by
    rw [← map_star, star_lowerMatrix]
  have hw : star (lift X (wOp X)) = lift X (wBarOp X) := by rw [← map_star, star_wOp]
  have hw' : star (lift X (wBarOp X)) = lift X (wOp X) := by rw [← map_star, star_wBarOp]
  rw [bottOperator, star_add, star_mul, star_mul, hu, hl, hw, hw', ← amp_lift_comm,
    ← amp_lift_comm, add_comm]

theorem grading_bottOperator :
    amp X gradingMatrix * bottOperator X = -(bottOperator X * amp X gradingMatrix) := by
  have h (m : Matrix (Fin 2) (Fin 2) ℝ) (hm : gradingMatrix * m = -(m * gradingMatrix))
      (T : (planeModule X).adjointable) :
      amp X gradingMatrix * (amp X m * lift X T) =
        -(amp X m * lift X T * amp X gradingMatrix) := by
    rw [← mul_assoc, ← map_mul, hm, map_neg, map_mul, neg_mul, mul_assoc, mul_assoc,
      amp_lift_comm X gradingMatrix]
  rw [bottOperator, mul_add, add_mul, h upperMatrix grading_upper,
    h lowerMatrix grading_lower, neg_add]

theorem bottOperator_aOp (a : X.alg.carrier) :
    bottOperator X * lift X (aOp X a) = lift X (aOp X a) * bottOperator X := by
  have h (m : Matrix (Fin 2) (Fin 2) ℝ) (T : (planeModule X).adjointable)
      (hT : T * aOp X a = aOp X a * T) :
      amp X m * lift X T * lift X (aOp X a) = lift X (aOp X a) * (amp X m * lift X T) := by
    rw [mul_assoc, ← map_mul, hT, map_mul, ← mul_assoc, amp_lift_comm, mul_assoc]
  rw [bottOperator, add_mul, mul_add, h _ _ (wOp_aOp X a), h _ _ (wBarOp_aOp X a)]

theorem bottOperator_square (a : X.alg.carrier) :
    (bottOperator X * bottOperator X - 1) * lift X (aOp X a) = -lift X (radialOp X a) :=
  square_identity (amp X).toRingHom (lift X).toRingHom (amp_lift_comm X) upperMatrix lowerMatrix
    upperMatrix_square lowerMatrix_square upper_add_lower (wBarOp X) (wOp X) (aOp X a) (radialOp X a)
    (wOp_wBarOp_aOp X a) (wBarOp_wOp_aOp X a)

theorem lift_fullLeft_compact (b : (planeObj X).alg.carrier) :
    (lift X (fullLeftHom (planeObj X) b)).val ∈ (bottHilbert X).compactOperators := by
  have hid : IsCompactOperator (1 : Plane2 →L[ℝ] Plane2) :=
    ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, Metric.closedBall_mem_nhds _ one_pos⟩
  have h := scalarCoeffAmpCompact Plane2 (planeObj X).alg.carrier (planeModule X) 1
    (compactOperator_mem_scalar Plane2 1 hid) (fullLeftHom (planeObj X) b)
    (selfLeft_mem_compact
      (RealCStar.mem_closure_span_mul_star_rclike (planeObj X).admissible.2.1 b))
  rw [map_one] at h
  change 1 * (lift X (fullLeftHom (planeObj X) b)).val ∈ (bottHilbert X).compactOperators at h
  rwa [one_mul] at h

theorem lift_act (g : G) (T : (planeModule X).adjointable) (T' : (planeModule X).adjointable)
    (h : ∀ f : sub X, (planeObj X).alg.action g (T.val f) =
      T'.val ((planeObj X).alg.action g f)) (z : (bottHilbert X).V) :
    (bottModule X).act g ((lift X T).val z) = (lift X T').val ((bottModule X).act g z) := by
  let actMap := ((bottModule X).act g).toLinearIsometry.toContinuousLinearMap
  have he : actMap.comp (lift X T).val = (lift X T').val.comp actMap := by
    apply HilbertTensor.ext_tmul (planeModule X) Plane2
    intro v f
    change (bottModule X).act g ((lift X T).val (tm X v f)) =
      (lift X T').val ((bottModule X).act g (tm X v f))
    have ht (f' : (planeModule X).V) : (bottModule X).act g (tm X v f') =
        tm X v ((planeObj X).alg.action g f') :=
      BottScalarCycle.tensor_act_tmul (planeObj X) Plane2 baseVector norm_baseVector g v f'
    rw [lift_tm, ht, ht, lift_tm]
    exact congrArg (tm X v) (h f)
  exact DFunLike.congr_fun he z

theorem amp_act (g : G) (m : Matrix (Fin 2) (Fin 2) ℝ) (z : (bottHilbert X).V) :
    (bottModule X).act g ((amp X m).val z) = (amp X m).val ((bottModule X).act g z) :=
  BottScalarCycle.matrixAmp_act (planeObj X) Plane2 baseVector norm_baseVector g (matrixOp m) z

theorem bottOperator_act (g : G) (z : (bottHilbert X).V) :
    (bottModule X).act g ((bottOperator X).val z) = (bottOperator X).val ((bottModule X).act g z) := by
  change (bottModule X).act g ((amp X upperMatrix).val ((lift X (wOp X)).val z) +
      (amp X lowerMatrix).val ((lift X (wBarOp X)).val z)) =
    (amp X upperMatrix).val ((lift X (wOp X)).val ((bottModule X).act g z)) +
      (amp X lowerMatrix).val ((lift X (wBarOp X)).val ((bottModule X).act g z))
  rw [map_add, amp_act, amp_act,
    lift_act X g (wOp X) (wOp X) (fun f => (mulElement_act X bottFunction g f).symm),
    lift_act X g (wBarOp X) (wBarOp X) (fun f => (mulElement_act X bottFunction.conjugate g f).symm)]

theorem bottOperator_translateMap (g : G) :
    (bottModule X).translateMap g (bottOperator X).val = (bottOperator X).val := by
  refine ContinuousLinearMap.ext fun z => ?_
  change (bottModule X).act g ((bottOperator X).val ((bottModule X).act g⁻¹ z)) =
    (bottOperator X).val z
  rw [bottOperator_act, ← (bottModule X).act_mul, mul_inv_cancel, (bottModule X).act_one]

theorem bottRepresentation_translateMap (g : G) (a : X.alg.carrier) :
    (bottModule X).translateMap g (bottRepresentation X a) =
      bottRepresentation X (X.alg.action g a) := by
  refine ContinuousLinearMap.ext fun z => ?_
  change (bottModule X).act g ((lift X (aOp X a)).val ((bottModule X).act g⁻¹ z)) =
    (lift X (aOp X (X.alg.action g a))).val z
  rw [lift_act X g (aOp X a) (aOp X (X.alg.action g a)) (fun f => constElement_act X a g f),
    ← (bottModule X).act_mul, mul_inv_cancel, (bottModule X).act_one]

theorem norm_bottRepresentation_le (a : X.alg.carrier) : ‖bottRepresentation X a‖ ≤ ‖a‖ :=
  (coeffAmp_norm_le Plane2 (planeObj X).alg.carrier (planeModule X) (aOp X a)).trans
    (norm_constHom_le X a)

def bottCycle : X.Cycle (planeObj X) where
  E := bottModule X
  countablyGenerated := BottScalarCycle.tensor_countablyGenerated (planeObj X) Plane2
  grading := amp X gradingMatrix
  grading_star := by
    change star (amp X gradingMatrix) = amp X gradingMatrix
    rw [← map_star, star_gradingMatrix]
  grading_square := by rw [← map_mul, gradingMatrix_square, map_one]
  grading_equivariant g :=
    BottScalarCycle.amp_equivariant (planeObj X) Plane2 baseVector norm_baseVector g
      (matrixOp gradingMatrix)
  representation := bottRepresentation X
  representation_star a := by
    change (bottHilbert X).IsAdjoint (lift X (aOp X a)).val (lift X (aOp X (star a))).val
    have h : lift X (aOp X (star a)) = star (lift X (aOp X a)) := by
      rw [← map_star]
      exact congrArg (lift X) (map_star (constHom X) a)
    rw [h]
    exact (bottHilbert X).isAdjoint_star _
  representation_bound := norm_bottRepresentation_le X
  representation_even a :=
    congrArg Subtype.val (amp_lift_comm X gradingMatrix (aOp X a))
  representation_equivariant := bottRepresentation_translateMap X
  operator := bottOperator X
  operator_odd := grading_bottOperator X
  compact_commutator a := by
    have h : (bottOperator X).val * bottRepresentation X a =
        bottRepresentation X a * (bottOperator X).val :=
      congrArg Subtype.val (bottOperator_aOp X a)
    rw [h, sub_self]
    exact Submodule.zero_mem _
  compact_square a := by
    have h : ((bottOperator X).val * (bottOperator X).val - 1) * bottRepresentation X a =
        -(lift X (radialOp X a)).val :=
      congrArg Subtype.val (bottOperator_square X a)
    rw [h]
    exact Submodule.neg_mem _ (lift_fullLeft_compact X (radialElement X a))
  compact_adjoint a := by
    rw [star_bottOperator, sub_self, zero_mul]
    exact Submodule.zero_mem _
  compact_equivariance g a := by
    rw [bottOperator_translateMap, sub_self, zero_mul]
    exact Submodule.zero_mem _
  continuous_domain := inferInstanceAs X.alg.action.StronglyContinuous
  continuous_codomain := (planeObj X).continuous
  continuous_module := inferInstance
  continuous_equivariance_defect a := by
    have e : (fun g : G => ((bottModule X).translateMap g (bottOperator X).val -
        (bottOperator X).val) * bottRepresentation X a) = fun _ => 0 := by
      funext g
      rw [bottOperator_translateMap, sub_self, zero_mul]
    rw [e]
    exact continuous_const

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def bottClass : X ⟶ planeObj X := cls (bottCycle X)

end Bost.KK.Bott11
