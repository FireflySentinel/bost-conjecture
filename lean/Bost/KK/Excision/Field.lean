module

public import Bost.KK.Excision.Tensor

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace Set Filter
open scoped ZeroAtInfty BoundedContinuousFunction Matrix.Norms.L2Operator Topology

namespace Bost.KK.Excision.Family

open Analytic Statement Criterion Criterion.Universal BottTensor Suspension BottCycle

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B C : Obj.{u} ℂ G}
  (N : EquivariantHilbertModule.{u} B.alg.action)

local notation "H" => EuclideanSpace ℂ (Fin 2 × Fin 8)
local notation "A" => B.alg.carrier
local notation "K₀" => EquivariantHilbertModule.hilbert N
local notation "L" => HilbertTensor.hilb (𝕜 := ℂ) K₀ H
local notation "J₀" => openCube 8
local notation "Q₀" => c0Module (And.left (And.right B.admissible)) L J₀

local instance fieldCStar : Fact (IsCStar ℂ A) := ⟨B.admissible.2.1⟩

local instance fieldTensorStar : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

local instance familyFieldStar : StarRing (Q₀).adjointable := Suspension.c0Module_starRing _ _ _

abbrev moduleE : EquivariantHilbertModule (B.suspN 8).alg.action :=
  c0Equivariant B.admissible.2.1 (tensorN N) J₀ (B.suspN 8).alg.action (fun _ _ _ => rfl)

instance [N.StronglyContinuous] : (moduleE N).StronglyContinuous :=
  c0Equivariant_stronglyContinuous
  B.admissible.2.1 (tensorN N) J₀ (B.suspN 8).alg.action (fun _ _ _ => rfl)

def grading : (Q₀).adjointable :=
  constHom B.admissible.2.1 L J₀ (matrixAmp N (BottMatrix.parity ℂ))

theorem grading_star : star (grading N) = grading N := by
  rw [grading, ← map_star, ← map_star, BottMatrix.parity_star]

theorem grading_square : grading N * grading N = 1 := by
  rw [grading, ← map_mul, ← map_mul, BottMatrix.parity_square, map_one, map_one]

structure Rep where
  φ : openCube 8 → C.alg.carrier →⋆ₙₐ[ℂ] (K₀).adjointable
  continuous : ∀ c, Continuous fun x => φ x c
  norm_le : ∀ x c, ‖φ x c‖ ≤ ‖c‖
  equivariant : ∀ x g c n, N.act g ((φ x c).val n) = (φ x (C.alg.action g c)).val (N.act g n)

variable {N}

def Rep.op (r : Rep (C := C) N) (c : C.alg.carrier) : J₀ →ᵇ ((L).V →L[ℂ] (L).V) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (coeff N (r.φ x c)).val)
    ((coeffCLM N).continuous.comp (r.continuous c)) ‖c‖ fun x =>
    (coeff_norm_le N (r.φ x c)).trans (r.norm_le x c)

def Rep.hom (r : Rep (C := C) N) :
    C.alg.carrier →ₙₐ[ℂ] ((Q₀).V →L[ℂ] (Q₀).V) where
  toFun c := field (r.op c)
  map_zero' := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => by
    change (coeff N (r.φ x 0)).val (v x) = 0
    rw [map_zero, map_zero]
    rfl
  map_add' a b := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => by
    change (coeff N (r.φ x (a + b))).val (v x) =
      (coeff N (r.φ x a)).val (v x) + (coeff N (r.φ x b)).val (v x)
    rw [map_add, map_add]
    rfl
  map_smul' z a := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => by
    change (coeff N (r.φ x (z • a))).val (v x) = z • (coeff N (r.φ x a)).val (v x)
    rw [map_smul, map_smul]
    rfl
  map_mul' a b := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => by
    change (coeff N (r.φ x (a * b))).val (v x) =
      (coeff N (r.φ x a)).val ((coeff N (r.φ x b)).val (v x))
    rw [map_mul, map_mul]
    rfl

variable (N) in
structure Op where
  F : openCube 8 → (L).adjointable
  continuous : Continuous F
  norm_le : ∀ x, ‖F x‖ ≤ 1
  selfAdjoint : ∀ x, star (F x) = F x
  odd : ∀ x, matrixAmp N (BottMatrix.parity ℂ) * F x = -(F x * matrixAmp N (BottMatrix.parity ℂ))
  equivariant : ∀ x g w, (tensorN N).act g ((F x).val w) = (F x).val ((tensorN N).act g w)

def Op.bounded (F : Op N) : J₀ →ᵇ ((L).V →L[ℂ] (L).V) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (F.F x).val)
    (continuous_subtype_val.comp F.continuous) 1 F.norm_le

theorem Op.adjoint_field (F : Op N) : (Q₀).IsAdjoint (field F.bounded) (field F.bounded) :=
  isAdjoint_field B.admissible.2.1 fun x => by
    change (L).IsAdjoint (F.F x).val (F.F x).val
    have h := (L).isAdjoint_star (F.F x)
    rwa [F.selfAdjoint] at h

def Op.operator (F : Op N) : (Q₀).adjointable :=
  ⟨field F.bounded, field F.bounded, F.adjoint_field⟩

theorem Op.operator_star (F : Op N) : star F.operator = F.operator :=
  Subtype.ext (((Q₀).isAdjoint_star F.operator).unique F.adjoint_field)

theorem field_compact_of (T : openCube 8 → ((L).V →L[ℂ] (L).V)) (hc : Continuous T)
    (h0 : Tendsto T (cocompact (openCube 8)) (𝓝 0)) (hk : ∀ x, T x ∈ (L).compactOperators)
    (S : (Q₀).V →L[ℂ] (Q₀).V) (hS : ∀ (v : (Q₀).V) x, S v x = T x (v x)) :
    S ∈ (Q₀).compactOperators := by
  let T₀ : C₀(J₀, (L).V →L[ℂ] (L).V) := ⟨⟨T, hc⟩, h0⟩
  have he : S = field (toBCFCLM (𝕜 := ℂ) T₀) :=
    ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => hS v x
  rw [he]
  exact field_mem_compact B.admissible.2.1 (M := L) (Y := J₀) T₀ hk

structure Compatible (r : Rep (C := C) N) (F : Op N) : Prop where
  commutator_compact : ∀ x c, (F.F x).val * (coeff N (r.φ x c)).val -
    (coeff N (r.φ x c)).val * (F.F x).val ∈ (L).compactOperators
  commutator_zero : ∀ c, Tendsto (fun x => (F.F x).val * (coeff N (r.φ x c)).val -
    (coeff N (r.φ x c)).val * (F.F x).val) (cocompact (openCube 8)) (𝓝 0)
  square_compact : ∀ x c,
    ((F.F x).val * (F.F x).val - 1) * (coeff N (r.φ x c)).val ∈ (L).compactOperators
  square_zero : ∀ c, Tendsto (fun x => ((F.F x).val * (F.F x).val - 1) * (coeff N (r.φ x c)).val)
    (cocompact (openCube 8)) (𝓝 0)

end Bost.KK.Excision.Family
