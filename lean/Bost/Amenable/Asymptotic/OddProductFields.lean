module

public import Bost.Amenable.Asymptotic.RhoModule
public import Bost.Amenable.HigsonKasparovOddSuspensionWeights

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Suspension Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance oddFieldsCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

abbrev SquareField :=
  openCube 1 →ᵇ (openCube 1 →ᵇ E.module.hilbert.adjointable)

theorem norm_fieldHom_le {C : Obj.{u} ℂ G} (F : HilbertObj C)
    (w : openCube 1 →ᵇ F.module.hilbert.adjointable) : ‖fieldHom F w‖ ≤ ‖w‖ :=
  have : Fact (IsCStar ℂ C.alg.carrier) := ⟨C.admissible.2.1⟩
  (norm_field_le (valFamily F w)).trans
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg w) _)

def innerFieldHom (V : SquareField E) : openCube 1 →ᵇ E.suspension.module.hilbert.adjointable :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun s => fieldHom E (V s))
    ((continuous_fieldHom E).comp V.continuous) ‖V‖ fun s =>
    (norm_fieldHom_le E (V s)).trans (V.norm_coe_le_norm s)

def biOperator (V : SquareField E) : E.suspension.suspension.module.hilbert.adjointable :=
  fieldOperator E.suspension (innerFieldHom E V)

theorem biOperator_isAdjoint (V : SquareField E) :
    E.suspension.suspension.module.hilbert.IsAdjoint (biOperator E V).val
      (biOperator E (star V)).val := fun _ _ =>
  ZeroAtInftyContinuousMap.ext fun s => ZeroAtInftyContinuousMap.ext fun r =>
    E.module.hilbert.isAdjoint_star (V s r) _ _

def biHom : SquareField E →⋆ₐ[ℂ] E.suspension.suspension.module.hilbert.adjointable where
  toFun := biOperator E
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
  commutes' _ := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_star' V := Subtype.ext
    (((E.suspension.suspension.module.hilbert.isAdjoint_star (biOperator E V)).unique
      (biOperator_isAdjoint E V)).symm)

theorem biHom_apply (V : SquareField E) (w : E.suspension.suspension.module.hilbert.V)
    (s r : openCube 1) :
    (show C₀(openCube 1, E.module.hilbert.V) from
      (show C₀(openCube 1, E.suspension.module.hilbert.V) from (biHom E V).val w) s) r =
    (V s r).val ((show C₀(openCube 1, E.module.hilbert.V) from
      (show C₀(openCube 1, E.suspension.module.hilbert.V) from w) s) r) := rfl

theorem continuous_biHom : Continuous (biHom E) :=
  AddMonoidHomClass.continuous_of_bound (biHom E) 1 fun V => by
    rw [one_mul]
    exact (norm_fieldHom_le E.suspension (innerFieldHom E V)).trans
      (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg V) _)

def squareConstant (T : E.module.hilbert.adjointable) : SquareField E :=
  BoundedContinuousFunction.const (openCube 1) (BoundedContinuousFunction.const (openCube 1) T)

def outerScalar (f : openCube 1 →ᵇ ℂ) : SquareField E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => BoundedContinuousFunction.const (openCube 1) (f s • 1))
    (by
      have h : Continuous fun c : ℂ => BoundedContinuousFunction.const (openCube 1)
          (c • (1 : E.module.hilbert.adjointable)) :=
        (LipschitzWith.of_dist_le_mul (K := ‖(1 : E.module.hilbert.adjointable)‖₊) fun a b =>
          (BoundedContinuousFunction.dist_le (by positivity)).mpr fun _ => by
            change dist (a • (1 : E.module.hilbert.adjointable)) (b • 1) ≤ _
            rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, coe_nnnorm, mul_comm]).continuous
      exact h.comp f.continuous)
    (‖f‖ * ‖(1 : E.module.hilbert.adjointable)‖) fun s =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun _ => by
      change ‖f s • (1 : E.module.hilbert.adjointable)‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm s) (norm_nonneg _)

def innerScalar (f : openCube 1 →ᵇ ℂ) : SquareField E :=
  BoundedContinuousFunction.const (openCube 1)
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun r => f r • (1 : E.module.hilbert.adjointable)) (f.continuous.smul continuous_const)
      (‖f‖ * ‖(1 : E.module.hilbert.adjointable)‖) fun r => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm r) (norm_nonneg _))

@[simp] theorem squareConstant_apply (T : E.module.hilbert.adjointable) (s r : openCube 1) :
    squareConstant E T s r = T := rfl

@[simp] theorem outerScalar_apply (f : openCube 1 →ᵇ ℂ) (s r : openCube 1) :
    outerScalar E f s r = f s • 1 := rfl

@[simp] theorem innerScalar_apply (f : openCube 1 →ᵇ ℂ) (s r : openCube 1) :
    innerScalar E f s r = f r • 1 := rfl

def squareTensor (U : C₀(openCube 1, E.module.hilbert.adjointable)) (w : C₀(openCube 1, ℂ)) :
    SquareField E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => BoundedContinuousFunction.ofNormedAddCommGroup (fun r => w r • U s)
      (w.continuous.smul continuous_const) (‖w.toBCF‖ * ‖U s‖) fun r => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (w.toBCF.norm_coe_le_norm r) (norm_nonneg _))
    (by
      refine (LipschitzWith.of_dist_le_mul (K := ‖w.toBCF‖₊) (f := fun T : E.module.hilbert.adjointable =>
        BoundedContinuousFunction.ofNormedAddCommGroup (fun r => w r • T)
          (w.continuous.smul continuous_const) (‖w.toBCF‖ * ‖T‖) fun r => by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (w.toBCF.norm_coe_le_norm r) (norm_nonneg _))
        fun a b => ?_).continuous.comp U.continuous
      refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun r => ?_
      change dist (w r • a) (w r • b) ≤ _
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnnorm]
      exact mul_le_mul_of_nonneg_right (w.toBCF.norm_coe_le_norm r) (norm_nonneg _))
    (‖w.toBCF‖ * ‖U.toBCF‖) fun s =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun r => by
      change ‖w r • U s‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul (w.toBCF.norm_coe_le_norm r) (U.toBCF.norm_coe_le_norm s) (norm_nonneg _)
        (norm_nonneg _)

@[simp] theorem squareTensor_apply (U : C₀(openCube 1, E.module.hilbert.adjointable))
    (w : C₀(openCube 1, ℂ)) (s r : openCube 1) : squareTensor E U w s r = w r • U s := rfl

theorem biHom_squareTensor_mem (U : C₀(openCube 1, E.module.hilbert.adjointable))
    (w : C₀(openCube 1, ℂ)) (hU : ∀ s, (U s).val ∈ E.module.hilbert.compactOperators) :
    (biHom E (squareTensor E U w)).val ∈
      E.suspension.suspension.module.hilbert.compactOperators := by
  have hinner (s : openCube 1) : (fieldHom E (squareTensor E U w s)).val ∈
      E.suspension.module.hilbert.compactOperators := by
    refine fieldHom_mem E _ (fun r => E.module.hilbert.compactOperators.smul_mem _ (hU s)) ?_
    have h := Filter.Tendsto.smul_const (show Tendsto (fun r => w r) (cocompact (openCube 1)) (𝓝 0)
      from w.zero_at_infty') (U s)
    rwa [zero_smul] at h
  refine fieldHom_mem E.suspension (innerFieldHom E (squareTensor E U w)) hinner ?_
  have hb : ∀ s, ‖innerFieldHom E (squareTensor E U w) s‖ ≤ ‖w.toBCF‖ * ‖U s‖ := fun s =>
    (norm_fieldHom_le E _).trans <|
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun r => by
        change ‖w r • U s‖ ≤ _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (w.toBCF.norm_coe_le_norm r) (norm_nonneg _)
  refine squeeze_zero_norm hb ?_
  have h := (tendsto_norm_zero.comp (show Tendsto (fun s => U s) (cocompact (openCube 1)) (𝓝 0)
    from U.zero_at_infty')).const_mul ‖w.toBCF‖
  rwa [mul_zero] at h

def translateSquare (g : G) (V : SquareField E) : SquareField E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun s => translateFamily E g (V s))
    (by
      refine (LipschitzWith.of_dist_le_mul (K := 1) (f := translateFamily E g) fun a b => ?_
        ).continuous.comp V.continuous
      rw [NNReal.coe_one, one_mul]
      refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun r => ?_
      change dist (multiplierAction E.module g (a r)) (multiplierAction E.module g (b r)) ≤ _
      rw [(AddMonoidHomClass.isometry_of_norm (multiplierAction E.module g)
        ((multiplierAction E.module).norm_toMonoidHom g)).dist_eq]
      exact a.dist_coe_le_dist r)
    ‖V‖ fun s => (BoundedContinuousFunction.norm_le (norm_nonneg V)).mpr fun r =>
      ((multiplierAction E.module).norm_toMonoidHom g (V s r)).trans_le
        (((V s).norm_coe_le_norm r).trans (V.norm_coe_le_norm s))

@[simp] theorem translateSquare_apply (g : G) (V : SquareField E) (s r : openCube 1) :
    translateSquare E g V s r = E.module.translate g (V s r) := rfl

theorem translate_biHom (g : G) (V : SquareField E) :
    E.suspension.suspension.module.translate g (biHom E V) = biHom E (translateSquare E g V) :=
  Subtype.ext (ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl)

end Bost.Asymptotic
