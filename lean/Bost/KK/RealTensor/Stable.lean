module

public import Bost.KK.RealTensor.Object
public import Bost.KK.Existence.TensorRepresentation
public import Bost.KK.Homomorphism
public import Bost.KK.Group.Diagonal
public import Bost.Criterion.Universal.Morita
public import Bost.Criterion.Universal.FullCorner

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ContinuousLinearMap
open scoped TensorProduct

namespace Bost.KK.RealTensor

open Analytic Statement Existence KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (A : Obj.{u} ℝ G) {X : Obj.{u} ℝ PUnit.{1}} (D : CornerData X)

instance factProduct : Fact (IsCStar ℝ (Product X A)) := ⟨isCStar _ _⟩

theorem idInjective : Function.Injective (NonUnitalStarAlgHom.id ℝ X.alg.carrier) := fun _ _ h => h

theorem idIdeal (e j : X.alg.carrier) :
    ∃ k, NonUnitalStarAlgHom.id ℝ X.alg.carrier k = e * NonUnitalStarAlgHom.id ℝ X.alg.carrier j :=
  ⟨e * j, rfl⟩

theorem leftRightOperator_eq_mul (b : X.alg.carrier) (a : A.alg.carrier) (z : Product X A) :
    leftOperator (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X)) (idIdeal (X := X)) b (rightOperator a z) = tmul b a * z :=
  operator_ext (f := (leftOperator (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X)) (idIdeal (X := X)) b).comp (rightOperator a))
    (g := ContinuousLinearMap.mul ℝ (Product X A) (tmul b a)) (fun k c => by
      have hk : idealAct (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X)) (idIdeal (X := X)) b k = b * k :=
        map_idealAct (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X)) (idIdeal (X := X)) b k
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', rightOperator_tmul,
        leftOperator_tmul, hk, tmul_mul]) z

theorem leftOperator_norm_le (b : X.alg.carrier) (z : Product X A) :
    ‖leftOperator (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X)) (idIdeal (X := X)) b z‖ ≤ ‖b‖ * ‖z‖ := by
  refine denseRange_tens.induction_on z (isClosed_le
    (leftOperator _ _ _ b).continuous.norm (continuous_const.mul continuous_norm)) fun t => ?_
  rw [leftOperator_tens]
  obtain ⟨n, hn⟩ := idealAct_defect (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X)) (idIdeal (X := X)) b
  exact norm_le_of_star_mul_self_add (norm_nonneg b) (tens_map_identity_left _ n _ hn t t)

def productSelfAction : IsometricAction ℝ PUnit.{1} (Product X A) := IsometricAction.trivial

instance : (productSelfAction (X := X) A).PreservesStar := ⟨fun _ _ => rfl⟩

def productOperator (b : X.alg.carrier) : (selfHilbertModule (𝕜 := ℝ) (B := Product X A)).V →L[ℝ]
    (selfHilbertModule (𝕜 := ℝ) (B := Product X A)).V :=
  leftOperator (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X)) (idIdeal (X := X)) b

theorem productOperator_adjoint (b : X.alg.carrier) :
    (selfHilbertModule (𝕜 := ℝ) (B := Product X A)).IsAdjoint (productOperator A b)
      (productOperator A (star b)) := fun x y =>
  (leftMultiplierAction (A := A.alg.carrier) (NonUnitalStarAlgHom.id ℝ X.alg.carrier)
    (idInjective (X := X)) (idIdeal (X := X))).op_adjoint b x y

def productRepresentation : X.alg.carrier →ₙₐ[ℝ]
    (SumSpace (selfHilbertModule (𝕜 := ℝ) (B := Product X A))
        (selfHilbertModule (𝕜 := ℝ) (B := Product X A)) →L[ℝ]
      SumSpace (selfHilbertModule (𝕜 := ℝ) (B := Product X A))
        (selfHilbertModule (𝕜 := ℝ) (B := Product X A))) :=
  let T := leftMultiplierAction (A := A.alg.carrier) (NonUnitalStarAlgHom.id ℝ X.alg.carrier)
    (idInjective (X := X)) (idIdeal (X := X))
  { toFun := fun b => diagOp _ _ (productOperator A b) (productOperator A b)
    map_zero' := by
      have h (z : Product X A) : productOperator A (0 : X.alg.carrier) z = 0 := by
        change T.op 0 z = 0
        rw [← zero_smul ℝ (0 : X.alg.carrier), T.op_smul, zero_smul]
      exact ContinuousLinearMap.ext fun z => SumSpace.ext (h z.1) (h z.2)
    map_add' := fun b c => ContinuousLinearMap.ext fun z =>
      SumSpace.ext (T.op_add b c z.1) (T.op_add b c z.2)
    map_mul' := fun b c => ContinuousLinearMap.ext fun z =>
      SumSpace.ext (T.op_mul b c z.1) (T.op_mul b c z.2)
    map_smul' := fun r b => ContinuousLinearMap.ext fun z =>
      SumSpace.ext (T.op_smul r b z.1) (T.op_smul r b z.2) }

theorem productOperator_defect (b : X.alg.carrier) : ∃ R : Product X A → Product X A, ∀ x y,
    star (productOperator A b x) * productOperator A b y + star (R x) * R y =
      (‖b‖ ^ 2) • (star x * y) := by
  obtain ⟨f, hf⟩ := (leftMultiplierAction (A := A.alg.carrier)
    (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X))
    (idIdeal (X := X))).exists_defect_op b
  exact ⟨_, hf⟩

theorem norm_le_of_pair_add {p q r : Product X A} {c : ℝ} (hp : ∃ u v : Product X A,
      p = star u * u + star v * v) (hq : ∃ u v : Product X A, q = star u * u + star v * v)
    (h : p + q = (c ^ 2) • r) : ‖p‖ ≤ c ^ 2 * ‖r‖ := by
  let : PartialOrder (Ambient X.alg.carrier A.alg.carrier) := CStarAlgebra.spectralOrder _
  have : StarOrderedRing (Ambient X.alg.carrier A.alg.carrier) :=
    CStarAlgebra.spectralOrderedRing _
  have hpos (w : Product X A) (hw : ∃ u v : Product X A, w = star u * u + star v * v) :
      (0 : Ambient X.alg.carrier A.alg.carrier) ≤ w := by
    obtain ⟨u, v, rfl⟩ := hw
    exact add_nonneg (star_mul_self_nonneg (u : Ambient X.alg.carrier A.alg.carrier))
      (star_mul_self_nonneg (v : Ambient X.alg.carrier A.alg.carrier))
  have hle : (p : Ambient X.alg.carrier A.alg.carrier) ≤ ((c ^ 2) • r : Product X A) := by
    rw [← h]
    exact le_add_of_nonneg_right (hpos q hq)
  have hn : ‖p‖ ≤ ‖(c ^ 2) • r‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (hpos p hp)
  rwa [norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hn

theorem productRepresentation_norm_le (b : X.alg.carrier) :
    ‖productRepresentation A b‖ ≤ ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun z => ?_
  obtain ⟨R, hR⟩ := productOperator_defect A b
  let S := sumModule (selfHilbertModule (𝕜 := ℝ) (B := Product X A))
    (selfHilbertModule (𝕜 := ℝ) (B := Product X A))
  let x₁ : Product X A := z.1
  let x₂ : Product X A := z.2
  let p : Product X A := S.inner (productRepresentation A b z) (productRepresentation A b z)
  let q : Product X A := star (R x₁) * R x₁ + star (R x₂) * R x₂
  let r : Product X A := S.inner z z
  have hpdef : p = star (productOperator A b x₁ : Product X A) * productOperator A b x₁ +
      star (productOperator A b x₂ : Product X A) * productOperator A b x₂ := rfl
  have hrdef : r = star x₁ * x₁ + star x₂ * x₂ := rfl
  have hpq : p + q = (‖b‖ ^ 2) • r := by
    rw [hpdef, hrdef, smul_add, ← hR, ← hR]
    exact add_add_add_comm _ _ _ _
  have hn : ‖p‖ ≤ ‖b‖ ^ 2 * ‖r‖ := norm_le_of_pair_add A ⟨_, _, hpdef⟩ ⟨_, _, rfl⟩ hpq
  have h₁ : ‖p‖ = ‖productRepresentation A b z‖ ^ 2 := S.inner_norm _
  have h₂ : ‖r‖ = ‖z‖ ^ 2 := S.inner_norm _
  rw [h₁, h₂, ← mul_pow] at hn
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 hn

end Bost.KK.RealTensor
