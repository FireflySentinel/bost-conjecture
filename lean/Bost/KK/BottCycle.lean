module

public import Bost.KK.BottRadial
public import Bost.KK.BottTensorAmp
public import Bost.KK.Suspension
public import Bost.KK.Descent.Factorization.SplitCycle
public import Bost.Criterion.Universal.HilbertTensorAction
public import Bost.Analytic.HilbertModuleCountableGeneration

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Set Filter
open scoped ZeroAtInfty unitInterval BoundedContinuousFunction Matrix.Norms.L2Operator InnerProductSpace

namespace Bost.KK.BottCycle

open Analytic Statement Criterion Criterion.Universal BottTensor Suspension
open Factorization.Kernel



universe u v

set_option Elab.async false



variable (𝕜 : Type) [RCLike 𝕜] (G : Type v) [Group G] [TopologicalSpace G]

abbrev spinorSpace : GHilbertSpace 𝕜 G where
  H := EuclideanSpace 𝕜 (Fin 2 × Fin 8)
  U := 1
  isUnitary _ := by simp
  continuous _ := continuous_const
  unit := EuclideanSpace.basisFun (Fin 2 × Fin 8) 𝕜 (0,0)
  norm_unit := (EuclideanSpace.basisFun (Fin 2 × Fin 8) 𝕜).orthonormal.1 (0,0)

variable {𝕜 G} (X : Obj.{u} 𝕜 G)

local notation "A" => X.alg.carrier
local notation "H" => EuclideanSpace 𝕜 (Fin 2 × Fin 8)
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)

local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩

abbrev tensorModule : EquivariantHilbertModule X.alg.action :=
  HilbertTensor.equivariant (spinorSpace 𝕜 G) (selfEquivariantModule X.alg.action)

local notation "L" => HilbertTensor.hilb (𝕜 := 𝕜) M H
local notation "J₀" => (openCube 8)
local notation "U" => scalarModule (𝕜 := 𝕜) H

local instance : (selfEquivariantModule X.alg.action).StronglyContinuous :=
  ⟨fun x => IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) x⟩

instance : (tensorModule X).StronglyContinuous := HilbertTensor.moduleContinuous _ _

instance : SeparableSpace (L).V := HilbertTensor.separableSpace M H

local instance : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

theorem tensor_countablyGenerated : (L).CountablyGenerated := by
  let x := denseSeq ((L).V)
  let S := Submodule.span 𝕜 {z : (L).V | ∃ (n : ℕ) (b : A), (L).right b (x n) = z}
  have hr (b : A) (v : (L).V) : (L).right b v ∈ S.topologicalClosure := by
    change (L).right b v ∈ (S.topologicalClosure : Set (L).V)
    rw [Submodule.topologicalClosure_coe]
    exact map_mem_closure (f := (L).right b) ((L).right b).continuous (denseRange_denseSeq _ v)
      (fun _ h => by
        rcases h with ⟨n,rfl⟩
        exact Submodule.subset_span ⟨n,b,rfl⟩)
  have ht (v : H) (b : A) : HilbertTensor.tmul M H v b ∈ S.topologicalClosure := by
    let F := HilbertTensor.tmul M H v
    have hspan : Submodule.span 𝕜 (range fun p : A × A => p.1 * star p.2) ≤
        S.topologicalClosure.comap F.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨a,c⟩,rfl⟩
      change F (a * star c) ∈ S.topologicalClosure
      rw [show F (a * star c) = (L).right (star c) (F a) from
        (HilbertTensor.right_tmul_eq M H (star c) v a).symm]
      exact hr _ _
    exact closure_minimal (fun a ha => hspan ha)
      ((Submodule.isClosed_topologicalClosure S).preimage F.continuous)
      (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 b)
  refine ⟨x,fun v => ?_⟩
  change v ∈ closure (S : Set (L).V)
  rw [← Submodule.topologicalClosure_coe]
  apply closure_minimal (t := (S.topologicalClosure : Set (L).V))
    (s := ((Submodule.span 𝕜 (range fun p : H × A => HilbertTensor.tmul M H p.1 p.2) : Submodule 𝕜 (L).V) : Set (L).V))
    _ (Submodule.isClosed_topologicalClosure S) ((HilbertTensor.dense_span_tmul M H) v)
  exact Submodule.span_le.mpr (by rintro _ ⟨⟨v,b⟩,rfl⟩; exact ht v b)

def matrixAmp : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) 𝕜 →⋆ₐ[𝕜] (L).adjointable :=
  (scalarAmpCLM' H A M).comp (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2 × Fin 8)).toStarAlgHom

theorem matrixAmp_norm_le (T : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) 𝕜) :
    ‖matrixAmp X T‖ ≤ ‖T‖ :=
  (scalarAmpCLM'_norm_le H A M ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2 × Fin 8)).toStarAlgHom T)).trans_eq rfl

theorem matrixAmp_continuous : Continuous (matrixAmp X) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun T => by rw [one_mul]; exact matrixAmp_norm_le X T)

def repBase : A →⋆ₙₐ[𝕜] (L).adjointable :=
  ((coeffAmp H A M).toNonUnitalStarAlgHom).comp (fullLeftHom X)

theorem repBase_norm_le (a : A) : ‖repBase X a‖ ≤ ‖a‖ :=
  (coeffAmp_norm_le H A M (fullLeftHom X a)).trans (fullLeft_norm (X := X) a)

def repBaseCLM : A →L[𝕜] ((L).V →L[𝕜] (L).V) :=
  ({toFun a := (repBase X a).val
    map_add' a b := by rw [map_add]; rfl
    map_smul' c a := by rw [map_smul]; rfl} : A →ₗ[𝕜] _).mkContinuous 1
      (fun a => by rw [one_mul]; exact repBase_norm_le X a)

theorem repBase_compact (a : A) : (repBase X a).val ∈ (L).compactOperators := by
  let K := (L).compactOperators
  let F := repBaseCLM X
  have hspan : Submodule.span 𝕜 (range fun p : A × A => p.1 * star p.2) ≤ K.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change (coeffAmp H A M (fullLeftHom X (x*star y))).val ∈ K
    have he : fullLeftHom X (x*star y) = (M).adjointableRankOne x y :=
      Subtype.ext (self_rankOne x y).symm
    rw [he]
    exact coeffAmp_rankOne_compact H A M x y
  exact closure_minimal (fun b hb => hspan hb) ((L).isClosed_compactOperators.preimage F.continuous)
    (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 a)

theorem matrixAmp_tmul (T : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) 𝕜) (v : H) (a : A) :
    (matrixAmp X T).val (HilbertTensor.tmul M H v a) =
      HilbertTensor.tmul M H ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2 × Fin 8)).toStarAlgHom T v) a := by
  rw [matrixAmp]
  apply scalarAmpCLM'_tmul

theorem repBase_tmul (a n : A) (v : H) :
    (repBase X a).val (HilbertTensor.tmul M H v n) = HilbertTensor.tmul M H v (a*n) := by
  rw [repBase]
  apply coeffAmp_tmul

theorem matrixAmp_commute_repBase (T : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) 𝕜) (a : A) :
    Commute (matrixAmp X T) (repBase X a) :=
by
  apply Subtype.ext
  apply HilbertTensor.ext_tmul M H
  intro v n
  change (matrixAmp X T).val ((repBase X a).val (HilbertTensor.tmul M H v n)) =
    (repBase X a).val ((matrixAmp X T).val (HilbertTensor.tmul M H v n))
  rw [repBase_tmul,matrixAmp_tmul,matrixAmp_tmul,repBase_tmul]

theorem tensor_act_tmul (g : G) (v : H) (n : A) :
    (tensorModule X).act g (HilbertTensor.tmul M H v n) =
      HilbertTensor.tmul M H v (X.alg.action g n) := by
  exact HilbertTensor.act_tmul (spinorSpace 𝕜 G) (selfEquivariantModule X.alg.action) g v n

theorem matrixAmp_act (g : G) (T : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) 𝕜) (w : (L).V) :
    (tensorModule X).act g ((matrixAmp X T).val w) =
      (matrixAmp X T).val ((tensorModule X).act g w) := by
  let actMap := ((tensorModule X).act g).toLinearIsometry.toContinuousLinearMap
  have he : actMap.comp (matrixAmp X T).val = (matrixAmp X T).val.comp actMap := by
    apply HilbertTensor.ext_tmul M H
    intro v n
    change (tensorModule X).act g ((matrixAmp X T).val (HilbertTensor.tmul M H v n)) =
      (matrixAmp X T).val ((tensorModule X).act g (HilbertTensor.tmul M H v n))
    rw [matrixAmp_tmul,tensor_act_tmul,tensor_act_tmul,matrixAmp_tmul]
  exact DFunLike.congr_fun he w

theorem repBase_act (g : G) (a : A) (w : (L).V) :
    (tensorModule X).act g ((repBase X a).val w) =
      (repBase X (X.alg.action g a)).val ((tensorModule X).act g w) := by
  let actMap := ((tensorModule X).act g).toLinearIsometry.toContinuousLinearMap
  have he : actMap.comp (repBase X a).val = (repBase X (X.alg.action g a)).val.comp actMap := by
    apply HilbertTensor.ext_tmul M H
    intro v n
    change (tensorModule X).act g ((repBase X a).val (HilbertTensor.tmul M H v n)) =
      (repBase X (X.alg.action g a)).val ((tensorModule X).act g (HilbertTensor.tmul M H v n))
    rw [repBase_tmul,tensor_act_tmul,tensor_act_tmul,repBase_tmul,map_mul]
  exact DFunLike.congr_fun he w

abbrev moduleE : EquivariantHilbertModule (X.suspN 8).alg.action :=
  c0Equivariant X.admissible.2.1 (tensorModule X) J₀ (X.suspN 8).alg.action (fun _ _ _ => rfl)

local notation "Q" => c0Module (And.left (And.right X.admissible)) L J₀

local instance : StarRing (Q).adjointable := Suspension.c0Module_starRing _ _ _

instance : (moduleE X).StronglyContinuous := c0Equivariant_stronglyContinuous
  X.admissible.2.1 (tensorModule X) J₀ (X.suspN 8).alg.action (fun _ _ _ => rfl)

def opPoint (t : openCube 8) : (L).adjointable :=
  matrixAmp X (BottRadial.cubeBounded 𝕜 t)

theorem opPoint_star (t : openCube 8) : star (opPoint X t) = opPoint X t := by
  rw [opPoint, ← map_star, BottRadial.cubeBounded_star]

theorem opPoint_square (t : openCube 8) :
    opPoint X t * opPoint X t = ((1-BottRadial.cubeDefect t:ℝ):𝕜) • 1 := by
  rw [opPoint, ← map_mul, BottRadial.cubeBounded_square, map_smul, map_one]

theorem opPoint_parity (t : openCube 8) :
    matrixAmp X (BottMatrix.parity 𝕜) * opPoint X t =
      -(opPoint X t * matrixAmp X (BottMatrix.parity 𝕜)) := by
  rw [opPoint, ← map_mul, ← map_mul, ← map_neg, BottRadial.cubeBounded_parity]

theorem opPoint_continuous : Continuous (opPoint X) :=
  (matrixAmp_continuous X).comp (BottRadial.cubeBounded_continuous 𝕜)

def opFamily : J₀ →ᵇ ((L).V →L[𝕜] (L).V) :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t => (opPoint X t).val,continuous_subtype_val.comp (opPoint_continuous X)⟩ 2
    (fun t u => by
      change dist (opPoint X t).val (opPoint X u).val ≤ 2
      rw [dist_eq_norm]
      have ht : ‖(opPoint X t).val‖ ≤ 1 := (matrixAmp_norm_le X _).trans (BottRadial.cubeBounded_norm_le 𝕜 t)
      have hu : ‖(opPoint X u).val‖ ≤ 1 := (matrixAmp_norm_le X _).trans (BottRadial.cubeBounded_norm_le 𝕜 u)
      exact (norm_sub_le _ _).trans (by linarith))

def operator : (Q).adjointable :=
  ⟨field (opFamily X),field (opFamily X),
    isAdjoint_field X.admissible.2.1 (fun t => by
      change (L).IsAdjoint (opPoint X t).val (opPoint X t).val
      have h := (L).isAdjoint_star (opPoint X t)
      rw [opPoint_star] at h
      exact h)⟩

theorem operator_star : star (operator X) = operator X := by
  apply Subtype.ext
  exact ((Q).isAdjoint_star (operator X)).unique (by
    exact isAdjoint_field X.admissible.2.1 (fun t => by
      change (L).IsAdjoint (opPoint X t).val (opPoint X t).val
      have h := (L).isAdjoint_star (opPoint X t)
      rw [opPoint_star] at h
      exact h))

def grading : (Q).adjointable :=
  constHom X.admissible.2.1 L J₀ (matrixAmp X (BottMatrix.parity 𝕜))

theorem grading_star : star (grading X) = grading X := by
  rw [grading,← map_star,← map_star,BottMatrix.parity_star]

theorem grading_square : grading X * grading X = 1 := by
  rw [grading,← map_mul,← map_mul,BottMatrix.parity_square,map_one,map_one]

def repAdj : A →⋆ₙₐ[𝕜] (Q).adjointable :=
  (constHom X.admissible.2.1 L J₀).toNonUnitalStarAlgHom.comp (repBase X)

def representation : A →ₙₐ[𝕜] ((Q).V →L[𝕜] (Q).V) where
  toFun a := constField (Y := J₀) (repBase X a).val
  map_zero' := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => by
    change (repBase X 0).val (v t) = 0
    rw [map_zero]
    rfl
  map_add' a b := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => by
    change (repBase X (a+b)).val (v t) = (repBase X a).val (v t) + (repBase X b).val (v t)
    rw [map_add]
    rfl
  map_smul' c a := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => by
    change (repBase X (c • a)).val (v t) = c • (repBase X a).val (v t)
    rw [map_smul]
    rfl
  map_mul' a b := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => by
    change (repBase X (a*b)).val (v t) = (repBase X a).val ((repBase X b).val (v t))
    rw [map_mul]
    rfl

theorem representation_bound (a : A) : ‖representation X a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro v
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg a) (norm_nonneg v))).mpr
  intro t
  change ‖(repBase X a).val (v t)‖ ≤ ‖a‖ * ‖v‖
  exact ((repBase X a).val.le_opNorm (v t)).trans
    (mul_le_mul (repBase_norm_le X a) (norm_apply_le v t) (norm_nonneg _) (norm_nonneg _))

theorem representation_even (a : A) :
    (grading X).val * representation X a = representation X a * (grading X).val := by
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro t
  exact congrArg (fun T : (L).adjointable => T.val (v t))
    (matrixAmp_commute_repBase X (BottMatrix.parity 𝕜) a).eq

theorem representation_equivariant (g : G) (a : A) :
    (moduleE X).translateMap g (representation X a) = representation X (X.alg.action g a) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro t
  change (tensorModule X).act g ((repBase X a).val ((tensorModule X).act g⁻¹ (v t))) =
    (repBase X (X.alg.action g a)).val (v t)
  rw [repBase_act,← (tensorModule X).act_mul,mul_inv_cancel,(tensorModule X).act_one]

theorem operator_equivariant (g : G) :
    (moduleE X).translateMap g (operator X).val = (operator X).val := by
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro t
  change (tensorModule X).act g ((matrixAmp X (BottRadial.cubeBounded 𝕜 t)).val
    ((tensorModule X).act g⁻¹ (v t))) = (matrixAmp X (BottRadial.cubeBounded 𝕜 t)).val (v t)
  rw [matrixAmp_act,← (tensorModule X).act_mul,mul_inv_cancel,(tensorModule X).act_one]

theorem grading_equivariant (g : G) : (moduleE X).translate g (grading X) = grading X := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro t
  change (tensorModule X).act g ((matrixAmp X (BottMatrix.parity 𝕜)).val
    ((tensorModule X).act g⁻¹ (v t))) = (matrixAmp X (BottMatrix.parity 𝕜)).val (v t)
  rw [matrixAmp_act,← (tensorModule X).act_mul,mul_inv_cancel,(tensorModule X).act_one]

theorem operator_odd : grading X * operator X = -(operator X * grading X) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro t
  exact congrArg (fun T : (L).adjointable => T.val (v t)) (opPoint_parity X t)

theorem operator_commute (a : A) :
    (operator X).val * representation X a = representation X a * (operator X).val := by
  apply ContinuousLinearMap.ext
  intro v
  apply ZeroAtInftyContinuousMap.ext
  intro t
  exact congrArg (fun T : (L).adjointable => T.val (v t))
    (matrixAmp_commute_repBase X (BottRadial.cubeBounded 𝕜 t) a).eq

def defectScalar (𝕜 : Type) [RCLike 𝕜] : C₀(openCube 8,𝕜) :=
  ofBound (fun t => -(BottRadial.cubeDefect t : 𝕜))
    ((RCLike.continuous_ofReal.comp BottRadial.cubeDefect.continuous).neg)
    BottRadial.cubeDefect 1
    (fun t => by rw [norm_neg,RCLike.norm_ofReal,Real.norm_eq_abs,one_mul])

def defectField (a : A) : C₀(J₀, (L).V →L[𝕜] (L).V) :=
  weighted (defectScalar 𝕜) (repBase X a).val

theorem defectScalar_value (t : openCube 8) :
    defectScalar 𝕜 t = -(BottRadial.cubeDefect t : 𝕜) := rfl

theorem opPoint_defect (t : openCube 8) (w : (L).V) :
    (opPoint X t).val ((opPoint X t).val w) - w = defectScalar 𝕜 t • w := by
  have h := congrArg (fun T : (L).adjointable => T.val w) (opPoint_square X t)
  change (opPoint X t).val ((opPoint X t).val w) =
    ((1-BottRadial.cubeDefect t:ℝ):𝕜) • w at h
  rw [h,defectScalar_value,RCLike.ofReal_sub,RCLike.ofReal_one,sub_smul,one_smul,neg_smul]
  abel

theorem compact_square (a : A) :
    (((operator X).val * (operator X).val - 1) * representation X a) ∈ (Q).compactOperators := by
  have he : (((operator X).val * (operator X).val - 1) * representation X a) =
      field (toBCFCLM (𝕜 := 𝕜) (defectField X a)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply ZeroAtInftyContinuousMap.ext
    intro t
    change (opPoint X t).val ((opPoint X t).val ((repBase X a).val (v t))) -
      (repBase X a).val (v t) = defectScalar 𝕜 t • (repBase X a).val (v t)
    exact opPoint_defect X t ((repBase X a).val (v t))
  rw [he]
  refine field_mem_compact X.admissible.2.1 (defectField X a) (fun t => ?_)
  change defectScalar 𝕜 t • (repBase X a).val ∈ (L).compactOperators
  exact Submodule.smul_mem _ _ (repBase_compact X a)

def bottCycle : X.Cycle (X.suspN 8) where
  E := moduleE X
  countablyGenerated := Suspension.countablyGenerated X.admissible.2.1 (tensor_countablyGenerated X)
  grading := grading X
  grading_star := grading_star X
  grading_square := grading_square X
  grading_equivariant := grading_equivariant X
  representation := representation X
  representation_star a := by
    apply isAdjoint_field X.admissible.2.1
    intro t
    change (L).IsAdjoint (repBase X a).val ((repBase X (star a)).val)
    rw [map_star]
    exact (L).isAdjoint_star (repBase X a)
  representation_bound := representation_bound X
  representation_even := representation_even X
  representation_equivariant := representation_equivariant X
  operator := operator X
  operator_odd := operator_odd X
  compact_commutator a := by rw [operator_commute,sub_self]; exact Submodule.zero_mem _
  compact_square := compact_square X
  compact_adjoint a := by
    change ((operator X).val - (star (operator X)).val) * representation X a ∈ (Q).compactOperators
    rw [operator_star,sub_self,zero_mul]
    exact Submodule.zero_mem _
  compact_equivariance g a := by rw [operator_equivariant,sub_self,zero_mul]; exact Submodule.zero_mem _
  continuous_domain := inferInstance
  continuous_codomain := inferInstance
  continuous_module := inferInstance
  continuous_equivariance_defect a := by
    change Continuous (fun g : G => ((moduleE X).translateMap g (operator X).val - (operator X).val) * representation X a)
    have he : (fun g : G => ((moduleE X).translateMap g (operator X).val - (operator X).val) * representation X a) =
        (fun _ : G => (0 : (Q).V →L[𝕜] (Q).V)) := by
      funext g
      rw [operator_equivariant,sub_self,zero_mul]
    rw [he]
    exact continuous_const

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def bottClass : X ⟶ X.suspN 8 := cls (bottCycle X)

end Bost.KK.BottCycle
