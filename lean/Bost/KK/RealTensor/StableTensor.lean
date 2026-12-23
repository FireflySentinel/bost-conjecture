module

public import Bost.KK.RealTensor.StableCycle
public import Bost.KK.Existence.TensorRepresentation

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped TensorProduct

namespace Bost.KK.RealTensor

open Analytic Statement KK.Group KK.Fiber

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (A : Obj.{u} ℝ G) (X : Obj.{u} ℝ PUnit.{1})
  (M : HilbertModule ℝ X.alg.carrier)

abbrev cornerPre : PreHilbert ℝ (Product X A) := (productCycle A X).rawTensorPreHilbert M

abbrev cornerTensor : HilbertModule ℝ (Product X A) := (productCycle A X).tensorHilbert M

theorem productOperator_rightOperator (b : X.alg.carrier) (a : A.alg.carrier) (w : Product X A) :
    productOperator A b (rightOperator a w) = rightOperator a (productOperator A b w) :=
  operator_ext (J := X.alg.carrier) (A := A.alg.carrier)
    (f := (productOperator (X := X) A b).comp (rightOperator a))
    (g := (rightOperator a).comp (productOperator (X := X) A b)) (fun j c => by
      change leftOperator (NonUnitalStarAlgHom.id ℝ X.alg.carrier) (idInjective (X := X))
          (idIdeal (X := X)) b (rightOperator a (tmul j c)) =
        rightOperator a (leftOperator (NonUnitalStarAlgHom.id ℝ X.alg.carrier)
          (idInjective (X := X)) (idIdeal (X := X)) b (tmul j c))
      rw [rightOperator_tmul, leftOperator_tmul, leftOperator_tmul, rightOperator_tmul]) w

def secondOperator (a : A.alg.carrier) :
    (productCycle A X).E.hilbert.V →L[ℝ] (productCycle A X).E.hilbert.V :=
  diagOp (productModule A X) (productModule A X) (rightOperator a) (rightOperator a)

theorem secondOperator_representation (a : A.alg.carrier) (b : X.alg.carrier)
    (y : (productCycle A X).E.hilbert.V) :
    (productCycle A X).representation b (secondOperator A X a y) =
      secondOperator A X a ((productCycle A X).representation b y) :=
  SumSpace.ext (productOperator_rightOperator A X b a y.1)
    (productOperator_rightOperator A X b a y.2)

theorem secondOperator_adjoint (a : A.alg.carrier) :
    (productCycle A X).E.hilbert.IsAdjoint (secondOperator A X a) (secondOperator A X (star a)) :=
  diagOp_isAdjoint (productModule A X) (productModule A X)
    (fun x y => (rightMultiplierAction (J := X.alg.carrier)
      (A := A.alg.carrier)).op_adjoint a x y)
    (fun x y => (rightMultiplierAction (J := X.alg.carrier)
      (A := A.alg.carrier)).op_adjoint a x y)

theorem cornerPre_pair_tmul (x x' : M.V) (y y' : (productCycle A X).E.hilbert.V) :
    (cornerPre A X M).pair ((productCycle A X).rawInternalTmul M x y)
        ((productCycle A X).rawInternalTmul M x' y') =
      (productCycle A X).E.hilbert.inner y ((productCycle A X).representation (M.inner x x') y') := by
  change (productCycle A X).rawInternalPairing M _ _ = _
  rw [KasparovCycle.rawInternalPairing_tmul_left, KasparovCycle.rawInternalPairingOn_tmul]

def rawSecond (S : (productCycle A X).E.hilbert.V →L[ℝ] (productCycle A X).E.hilbert.V) :
    (cornerPre A X M).X →ₗ[ℝ] (cornerPre A X M).X :=
  TensorProduct.map (LinearMap.id : M.V →ₗ[ℝ] M.V) S.toLinearMap

theorem rawSecond_tmul (S : (productCycle A X).E.hilbert.V →L[ℝ] (productCycle A X).E.hilbert.V) (x : M.V)
    (y : (productCycle A X).E.hilbert.V) :
    rawSecond A X M S ((productCycle A X).rawInternalTmul M x y) =
      (productCycle A X).rawInternalTmul M x (S y) := rfl

theorem rawTensor_induction {p : (cornerPre A X M).X → Prop}
    (tmul : ∀ x y, p ((productCycle A X).rawInternalTmul M x y))
    (add : ∀ s t, p s → p t → p (s + t)) (t : (cornerPre A X M).X) : p t := by
  change M.V ⊗[ℝ] (productCycle A X).E.hilbert.V at t
  induction t with
  | tmul x y => exact tmul x y
  | add s t hs ht => exact add s t hs ht

theorem rawSecond_defect (a : A.alg.carrier) : ∃ R : (productCycle A X).E.hilbert.V →L[ℝ]
    (productCycle A X).E.hilbert.V, ∀ t s : (cornerPre A X M).X,
      (cornerPre A X M).pair (rawSecond A X M (secondOperator A X a) t)
            (rawSecond A X M (secondOperator A X a) s) +
          (cornerPre A X M).pair (rawSecond A X M R t) (rawSecond A X M R s) =
        (‖a‖ ^ 2) • (cornerPre A X M).pair t s := by
  obtain ⟨f, hf⟩ := (rightMultiplierAction (J := X.alg.carrier)
    (A := A.alg.carrier)).exists_defect_op a
  let r : Product X A →L[ℝ] Product X A :=
    ‖a‖ • ContinuousLinearMap.id ℝ _ - rightOperator f
  let R : (productCycle A X).E.hilbert.V →L[ℝ] (productCycle A X).E.hilbert.V :=
    diagOp (productModule A X) (productModule A X) r r
  have hR (b : X.alg.carrier) (y : (productCycle A X).E.hilbert.V) :
      (productCycle A X).representation b (R y) = R ((productCycle A X).representation b y) := by
    have h (w : Product X A) : productOperator A b (r w) = r (productOperator A b w) := by
      change productOperator A b (‖a‖ • w - rightOperator f w) =
        ‖a‖ • productOperator A b w - rightOperator f (productOperator A b w)
      rw [map_sub, map_smul, productOperator_rightOperator]
    exact SumSpace.ext (h y.1) (h y.2)
  have hy (y y' : (productCycle A X).E.hilbert.V) :
      (productCycle A X).E.hilbert.inner (secondOperator A X a y) (secondOperator A X a y') +
          (productCycle A X).E.hilbert.inner (R y) (R y') =
        (‖a‖ ^ 2) • (productCycle A X).E.hilbert.inner y y' := by
    let y₁ : Product X A := y.1
    let y₂ : Product X A := y.2
    let z₁ : Product X A := y'.1
    let z₂ : Product X A := y'.2
    change (star (rightOperator a y₁) * rightOperator a z₁ +
          star (rightOperator a y₂) * rightOperator a z₂) +
        (star (‖a‖ • y₁ - rightOperator f y₁) * (‖a‖ • z₁ - rightOperator f z₁) +
          star (‖a‖ • y₂ - rightOperator f y₂) * (‖a‖ • z₂ - rightOperator f z₂)) =
      (‖a‖ ^ 2) • (star y₁ * z₁ + star y₂ * z₂)
    rw [add_add_add_comm, smul_add]
    exact congrArg₂ (· + ·) (hf y₁ z₁) (hf y₂ z₂)
  refine ⟨R, fun t s => ?_⟩
  induction t using rawTensor_induction with
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add, PreHilbert.pair_add_left, PreHilbert.pair_add_left,
      PreHilbert.pair_add_left, smul_add, ← h₁, ← h₂]
    exact add_add_add_comm _ _ _ _
  | tmul x y =>
    induction s using rawTensor_induction with
    | add s₁ s₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, map_add, map_add, smul_add, ← h₁, ← h₂]
      exact add_add_add_comm _ _ _ _
    | tmul x' y' =>
      have h₁ := cornerPre_pair_tmul A X M x x' (secondOperator A X a y) (secondOperator A X a y')
      have h₂ := cornerPre_pair_tmul A X M x x' (R y) (R y')
      have h₃ := cornerPre_pair_tmul A X M x x' y y'
      rw [secondOperator_representation] at h₁
      rw [hR] at h₂
      exact (congrArg₂ (· + ·) h₁ h₂).trans ((hy y _).trans
        (congrArg (fun z : Product X A => (‖a‖ ^ 2) • z) h₃.symm))

theorem rawSecond_bound (a : A.alg.carrier) (t : (cornerPre A X M).X) :
    ‖(cornerPre A X M).pair (rawSecond A X M (secondOperator A X a) t)
        (rawSecond A X M (secondOperator A X a) t)‖ ≤
      ‖a‖ ^ 2 * ‖(cornerPre A X M).pair t t‖ := by
  obtain ⟨R, hR⟩ := rawSecond_defect A X M a
  have h (s : (cornerPre A X M).X) : ∃ u v : Product X A,
      (cornerPre A X M).pair s s = star u * u + star v * v := by
    obtain ⟨c, hc⟩ := (cornerPre A X M).pair_nonneg s
    exact ⟨c, 0, by rw [star_zero, zero_mul, add_zero]; exact hc⟩
  exact norm_le_of_pair_add A (h _) (h (rawSecond A X M R t)) (hR t t)

def amplifiedSecond (a : A.alg.carrier) :
    (cornerTensor A X M).V →L[ℝ] (cornerTensor A X M).V :=
  (cornerPre A X M).extend (cornerPre A X M) (rawSecond A X M (secondOperator A X a)) ‖a‖
    (norm_nonneg a) (rawSecond_bound A X M a)

theorem amplifiedSecond_creation (a : A.alg.carrier) (x : M.V) (y : (productCycle A X).E.hilbert.V) :
    amplifiedSecond A X M a ((productCycle A X).generalTensorCreation M x y) =
      (productCycle A X).generalTensorCreation M x (secondOperator A X a y) :=
  (cornerPre A X M).extend_embed (cornerPre A X M) (rawSecond A X M (secondOperator A X a)) ‖a‖
    (norm_nonneg a) (rawSecond_bound A X M a) ((productCycle A X).rawInternalTmul M x y)

end Bost.KK.RealTensor
